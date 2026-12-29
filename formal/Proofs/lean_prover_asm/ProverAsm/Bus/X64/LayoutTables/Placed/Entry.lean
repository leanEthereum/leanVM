module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `placed`: the entry cut

The entry cut (`entry`: the frame, `place`, `base`, the result, the four label regions) from `KeccakPlacedPre`
(`entry_at`): its regions (`entry_regions`), well formed (`entry_wf`); the label regions' words are their bytes at the
entry (`labW_bytes`): the GOT slots', `E::ONE`'s and the switch table's.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The switch table's bytes are its words' first bytes. -/
theorem sw_bytes : ∀ i < 25, ∀ hi : i < (swBytes.map Nat.toUInt8).length,
    (swBytes.map Nat.toUInt8)[i] = byteOf (BitVec.ofNat 64 (swBytes.getD i 0)) 0 := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 384 labs

/-- **The entry's regions**: the frame, `place`, `base`, the result, the label regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 384, 392), (reg m0 .rsi, 64), (reg m0 .rdx, 24), (reg m0 .rdi, 24)] ++
        labRegs := by
  show [(g0 m0 17, 392), (g0 m0 4, 64), (g0 m0 3, 24), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 8),
    (g0 m0 20, 24), (g0 m0 21, 25)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 384 := by rw [g0, entryG_low (by decide)]; rfl
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 384 .rsi
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 384 .rdx
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 384 .rdi
  have hl : ∀ j (hj : j < 4), g0 m0 (18 + j) =
      (Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec := fun j hj => by
    unfold g0 entryG
    rw [dite_eq_left ⟨by omega, by simp [labs, gotLabs]; omega⟩]
    simp only [Nat.add_sub_cancel_left]
  rw [h17, h4, h3, h5, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide)]
  rfl

/-- The label regions apart from the frame and the result. -/
theorem lab_apart (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0)
    {r : BitVec 64 × Nat} (hr : r ∈ labRegs) :
    Apart (rspOf m0 - BitVec.ofNat 64 384) 392 r.1 r.2 ∧ Apart (reg m0 .rdi) 24 r.1 r.2 := by
  obtain ⟨-, hoff, -⟩ := lab_ok h r hr
  have hF := apart_frame hC hoff.2
  refine ⟨by unfold Apart at hF ⊢; omega, ?_⟩
  have hga := (h.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 24) (by simp)).2
  have hcon := h.2.2.2.2.2.2.2.2.2.2.2
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  have hgot : ∀ l ∈ runtimeSyms, Apart (reg m0 .rdi) 24 (gotAddr l) 8 := fun l hl =>
    apart_of_pt (by decide) (by decide) fun i hi j hj he => hga l hl j hj (by rw [← he]; exact inRange_add hi)
  rcases hr with rfl | rfl | rfl | rfl
  · exact hgot "malloc" (by simp [runtimeSyms])
  · exact hgot "free" (by simp [runtimeSyms])
  · obtain ⟨-, -, hap, -⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
    have := hap (reg m0 .rdi, 24) (by simp)
    unfold Apart at this ⊢
    simp only at this ⊢
    omega
  · obtain ⟨hT, hA, -⟩ := hcon.2 flushesRodata (by simp)
    have hm : (swLabel, swBytes.map Nat.toUInt8) ∈ flushesRodata := by decide
    have := hA (reg m0 .rdi, 24) (by simp) _ hm
    have hlen : (swBytes.map Nat.toUInt8).length = 25 := by decide
    rw [hlen] at this
    exact this

/-- **The entry's environment is well formed**: only the frame and the result writable. -/
theorem entry_wf (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 384) (by omega)
  have m1 : (reg m0 .rsi, 64) ∈ args m0 := by simp
  have m2 : (reg m0 .rdx, 24) ∈ args m0 := by simp
  have m3 : (reg m0 .rdi, 24) ∈ args m0 := by simp
  have hmapA : ∀ r ∈ args m0, Mapped m0.dmem r.1 r.2 := fun r hr => (h.2.2.2.2.2.2.2.2.1 r hr).1
  have hF : ∀ r ∈ args m0, Apart (rspOf m0 - BitVec.ofNat 64 384) 392 r.1 r.2 := fun r hr => by
    have := apart_frame hC ((args_facts h).1 r hr).2
    unfold Apart at this ⊢
    omega
  have hpw := (args_facts h).2
  simp only [args, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hpw
  obtain ⟨⟨a12, a13⟩, a23, -⟩ := hpw
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + _ ≤ _; rw [hlo]; omega
    | 1, hb => cases hb; exact ((args_facts h).1 _ m1).1
    | 2, hb => cases hb; exact ((args_facts h).1 _ m2).1
    | 3, hb => cases hb; exact ((args_facts h).1 _ m3).1
    | j + 4, hb =>
      obtain ⟨-, ⟨hnw, -⟩, -⟩ := lab_ok h _ (List.mem_of_getElem? hb)
      exact hnw
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact fun i hi => (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
    | 1, hb => cases hb; exact hmapA _ m1
    | 2, hb => cases hb; exact hmapA _ m2
    | 3, hb => cases hb; exact hmapA _ m3
    | j + 4, hb => exact (lab_ok h _ (List.mem_of_getElem? hb)).1
  · have hro' : r ∉ roR := hro
    rw [entry_regions] at hb hb'
    have f1 := hF _ m1
    have f2 := hF _ m2
    have f3 := hF _ m3
    unfold Apart at a12 a13 a23 f1 f2 f3
    dsimp only at a12 a13 a23 f1 f2 f3
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, j + 4, hb, hb' =>
      cases hb
      have := (lab_apart h hC (List.mem_of_getElem? hb')).1
      unfold Apart at this
      exact this
    | 3, 0, hb, hb' => cases hb; cases hb'; omega
    | 3, 1, hb, hb' => cases hb; cases hb'; omega
    | 3, 2, hb, hb' => cases hb; cases hb'; omega
    | 3, 3, _, _ => exact absurd rfl hne
    | 3, j + 4, hb, hb' =>
      cases hb
      have := (lab_apart h hC (List.mem_of_getElem? hb')).2
      unfold Apart at this
      exact this
    | 1, _, _, _ | 2, _, _, _ => exact absurd (by decide) hro'
    | j + 4, _, hb, _ =>
      have : j + 4 < 8 := by
        rcases Nat.lt_or_ge (j + 4) 8 with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none (by simp [labRegs, labs, gotLabs]; omega)] at hb; cases hb
      exact absurd (show j + 4 ∈ roR by simp only [roR, List.mem_cons, List.not_mem_nil]; omega) hro'

/-- The label regions' bases at the entry: label region `4 + j`'s base is `labs[j]`'s address. -/
theorem entry_base {j : Nat} (hj : j < labs.length) :
    (entry.envAt k (g0 m0) m0).base (4 + j) = (Kraken.Labels.label! labs[j].1).toBitVec :=
  entry_label_base (rest := [(4, 64), (3, 24), (5, 24)]) (k := k) (j := j) hj

/-- `E::ONE`'s words. -/
theorem one_lits {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eNew 1 0 0]) {env : Env} :
    ∀ w ∈ litsW 6 [1, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (one_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (one_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (one_bytes 2 (by decide) i hi)

/-- **The label regions' words are their bytes at the entry.** -/
theorem labW_bytes (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    ∀ w ∈ labW, ∀ i < w.n,
      m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hcon := h.2.2.2.2.2.2.2.2.2.2.2
  intro w hw i hi
  simp only [labW, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only at hi ⊢
    · rw [show 3 + 1 + 0 = 4 + 0 from rfl, entry_base (j := 0) (by decide), Nat.zero_add]
      exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
    · rw [show 3 + 1 + 1 = 4 + 1 from rfl, entry_base (j := 1) (by decide), Nat.zero_add]
      exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
  · obtain ⟨hes, -⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
    have hr : w.r = 4 + 2 := by
      simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
    rw [hr, entry_base (j := 2) (by decide)]
    exact one_lits hes w hw i hi
  · obtain ⟨⟨x, j⟩, hj, rfl⟩ := List.mem_map.mp hw
    obtain ⟨-, hjl, hxj⟩ := List.mem_zipIdx hj
    simp only [Nat.zero_add] at hjl hxj
    simp only at hi ⊢
    obtain rfl : i = 0 := by omega
    obtain ⟨hT, -, -⟩ := hcon.2 flushesRodata (by simp)
    have hm : (swLabel, swBytes.map Nat.toUInt8) ∈ flushesRodata := by decide
    have hb := (hT _ hm).1.1
    have hl : j < (swBytes.map Nat.toUInt8).length := by simp only [List.length_map]; exact hjl
    rw [show 7 = 4 + 3 from rfl, entry_base (j := 3) (by decide), Nat.add_zero]
    rw [show labs[3].1 = swLabel from rfl, hb j hl, sw_bytes j (by have : swBytes.length = 25 := rfl; omega) hl, hxj,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hjl]
    rfl

/-- **At the entry.** -/
theorem entry_at (h : KeccakPlacedPre rt S σ0 place fb tb m0) (hC : Ctx 384 S [] (σB σ0 (formBlocks tb)) m0) :
    AtP k S σ0 tb m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.toRel (At2.entry2b (entry_wf h hC) (labW_bytes h) (fun r b n hr i hi => ?_)
    (align_ok hC h.1.2.2.1 (by decide) (os := [40]) (fun o ho => by
        simp only [List.mem_singleton] at ho; subst ho; decide)
      (by rw [Cut.regions_get]; show some (g0 m0 17, 392) = _; rw [g0, entryG_low (by decide)]; rfl))
    h.1.2.1)
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (arg_mine h hC (r := (reg m0 .rsi, 64)) (by simp) hi).not_out hC
  | 2, hr => cases hr; exact (arg_mine h hC (r := (reg m0 .rdx, 24)) (by simp) hi).not_out hC
  | 3, hr => cases hr; exact (arg_mine h hC (r := (reg m0 .rdi, 24)) (by simp) hi).not_out hC
  | j + 4, hr => exact (lab_mine h hC (List.mem_of_getElem? hr) hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
