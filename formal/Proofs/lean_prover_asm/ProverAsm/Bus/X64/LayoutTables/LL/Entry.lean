module

public import ProverAsm.Bus.X64.LayoutTables.LL.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `layout_limb`: the entry cut

The entry cut (`entry`: the frame, the result, `missing`'s two words, the four label regions) from `LayoutLimbPre`
(`entry_at`), with the ghosts `gE`: the entry's (`entryG`), `missing`'s address (22), tag (23) and value (24).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The entry's ghosts: `entryG`, and `missing`'s address, tag and value (22 to 24). -/
def gE (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if j = 22 then off (rspOf m0) 8 else if j = 23 then word m0.dmem (off (rspOf m0) 8)
  else if j = 24 then word m0.dmem (off (rspOf m0) 16) else entryG m0 544 labs j

theorem gE_low {m0 : MachineData} {j : Nat} (hj : j < 22) : gE m0 j = entryG m0 544 labs j := by
  unfold gE
  split_ifs <;> first | omega | rfl

end

/-- The low five bits of a word. -/
theorem and31_toNat (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 31)).toNat = x.toNat % 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := gE m0

theorem g0_17 : g0 m0 17 = frB 544 m0 := by
  rw [g0, gE_low (by decide), entryG_low (by decide)]
  rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  rw [g0, gE_low (by cases r <;> decide), entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 544 r

theorem g0_lab {j : Nat} (hj : j < 4) :
    g0 m0 (18 + j) = (Kraken.Labels.label! (labs[j]'(by simp [labs, gotLabs]; omega)).1).toBitVec := by
  rw [g0, gE_low (by omega)]
  unfold entryG
  rw [dite_eq_left ⟨by omega, by simp [labs, gotLabs]; omega⟩]
  simp only [Nat.add_sub_cancel_left]

theorem g0_miss : MissG m0 (g0 m0) := by simp [MissG, g0, gE]

/-- **The entry's regions**: the frame, the result, `missing`, the label regions. -/
theorem entry_regs :
    entry.toCut.regions (g0 m0) = (frB 544 m0, 552) :: (reg m0 .rdi, 24) :: (off (rspOf m0) 8, 16) :: labRegs := by
  show [(g0 m0 17, 552), (g0 m0 5, 24), (g0 m0 22, 16), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 24),
    (g0 m0 21, 32)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show g0 m0 22 = off (rspOf m0) 8 from g0_miss,
    g0_lab (j := 0) (by decide), g0_lab (j := 1) (by decide), g0_lab (j := 2) (by decide),
    g0_lab (j := 3) (by decide)]
  rfl

theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      (frB 544 m0, 552) :: (reg m0 .rdi, 24) :: (off (rspOf m0) 8, 16) :: labRegs :=
  entry_regs

/-- The label regions apart from the frame, the result and `missing`'s words. -/
theorem lab_apart (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) {r : BitVec 64 × Nat}
    (hr : r ∈ labRegs) : Apart (frB 544 m0) 552 r.1 r.2 ∧ Apart (reg m0 .rdi) 24 r.1 r.2 := by
  obtain ⟨-, hoff, -⟩ := lab_ok h r hr
  have hF := apart_frame hC hoff.2
  refine ⟨by unfold Apart at hF ⊢; unfold frB; omega, ?_⟩
  have hga := (res_off h).2.2
  have hcon := pre_consts h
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
    have hm : (lcpiLabel, wordsLE [0, 0, 8, 0]) ∈ flushesRodata := by decide
    have := hA (reg m0 .rdi, 24) (by simp) _ hm
    have hlen : (wordsLE [0, 0, 8, 0]).length = 32 := by decide
    rw [hlen] at this
    exact this

/-- `missing`'s words apart from the frame. -/
theorem miss_apart (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) :
    Apart (frB 544 m0) 552 (off (rspOf m0) 8) 16 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hnw := (miss_nw h).1
  unfold NoWrap at hnw
  unfold Apart
  rw [rsp_sub (by omega)]
  have ho : (off (rspOf m0) 8).toNat = ((rspOf m0).toNat + 8) % 2 ^ 64 := by
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide)]
  rcases Nat.lt_or_ge ((rspOf m0).toNat + 8) (2 ^ 64) with h3 | h3
  · rw [ho, Nat.mod_eq_of_lt h3]; omega
  · rw [ho, show (rspOf m0).toNat + 8 = 2 ^ 64 by omega, Nat.mod_self]; omega

/-- **The entry's environment is well formed**: only the frame and the result writable. -/
theorem entry_wf (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 544) (by omega)
  have hFr : Apart (frB 544 m0) 552 (reg m0 .rdi) 24 := by
    have := apart_frame hC (res_off h).1.2
    unfold Apart at this ⊢
    unfold frB
    omega
  have hFm := miss_apart h hC
  have hmr := (miss_nw h).2.2
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + _ ≤ _; rw [hlo]; omega
    | 1, hb => cases hb; exact (res_off h).1.1
    | 2, hb => cases hb; exact (miss_nw h).1
    | j + 3, hb =>
      obtain ⟨-, ⟨hnw, -⟩, -⟩ := lab_ok h _ (List.mem_of_getElem? hb)
      exact hnw
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact fun i hi => (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
    | 1, hb => cases hb; exact (pre_res h).1
    | 2, hb => cases hb; exact miss_mapped h
    | j + 3, hb => exact (lab_ok h _ (List.mem_of_getElem? hb)).1
  · have hro' : r ∉ roR := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFr hFm hmr
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hFr
    | 0, 2, hb, hb' => cases hb; cases hb'; exact hFm
    | 0, j + 3, hb, hb' =>
      cases hb
      have := (lab_apart h hC (List.mem_of_getElem? hb')).1
      unfold Apart at this
      exact this
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, j + 3, hb, hb' =>
      cases hb
      have := (lab_apart h hC (List.mem_of_getElem? hb')).2
      unfold Apart at this
      exact this
    | 2, _, _, _ => exact absurd (by decide) hro'
    | j + 3, _, hb, _ =>
      have : j + 3 < 7 := by
        rcases Nat.lt_or_ge (j + 3) 7 with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none (by simp [labRegs, labs, gotLabs]; omega)] at hb; cases hb
      exact absurd (show j + 3 ∈ roR by simp only [roR, List.mem_cons, List.not_mem_nil]; omega) hro'

/-- `E::ONE`'s words. -/
theorem one_lits {d : DataMem} {a : BitVec 64} (hx : EsAt d a [eNew 1 0 0]) {env : Env} :
    ∀ w ∈ litsW 5 [1, 0, 0], ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  simp only [litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, Nat.zero_add] at hw
  rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢
  · exact (esAt_byte hx (j := 0 + i) (by omega)).trans (one_bytes 0 (by decide) i hi)
  · exact (esAt_byte hx (j := 8 + i) (by omega)).trans (one_bytes 1 (by decide) i hi)
  · exact (esAt_byte hx (j := 16 + i) (by omega)).trans (one_bytes 2 (by decide) i hi)

omit [Host] in
/-- `.LCPI1184_0`'s bytes are its words' bytes. -/
theorem lcpi_bytes : ∀ j < 4, ∀ i < 8, (wordsLE [0, 0, 8, 0])[8 * j + i]? =
    some (byteOf (BitVec.ofNat 64 ([0, 0, 8, 0].getD j 0)) i) := by decide

/-- **The entry's words are its bytes**: the return address, `missing`'s and the label regions'. -/
theorem entry_words (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0) {ret : BitVec 64} :
    ∀ w ∈ entry.words, ∀ i < w.n,
      m0.dmem.get? ((entry.env (g0 m0) m0 ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (entry.env (g0 m0) m0 ret)) i) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  set env := entry.env (g0 m0) m0 ret with henv
  have hreg : ∀ {r : Nat} {b : BitVec 64} {n : Nat},
      ((frB 544 m0, 552) :: (reg m0 .rdi, 24) :: (off (rspOf m0) 8, 16) :: labRegs)[r]? = some (b, n) →
        env.base r = b := fun hr =>
    Env.base_eq (env := env) (n := _) (by show (entry.toCut.regions _)[_]? = _; rw [entry_regs]; exact hr)
  have hv : ∀ j, (Sym.var j).eval env = g0 m0 j := fun _ => rfl
  have hmm := miss_mapped h
  have hcon := pre_consts h
  intro w hw i hi
  simp only [entry, Cut2.entry, List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | (hw | hw)
  · -- the return address
    simp only at hi ⊢
    rw [hreg (r := 0) rfl, show (Sym.var 16).eval env = word m0.dmem (rspOf m0) from by
      rw [hv, g0, gE_low (by decide), entryG_low (by decide)]; rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc, show frB 544 m0 + BitVec.ofNat 64 544 = rspOf m0 from
        BitVec.sub_add_cancel _ _]
    refine get?_of_word (fun j hj => ?_) hi
    have := (frame_ok hC (a := (rspOf m0 - BitVec.ofNat 64 544 + BitVec.ofNat 64 (544 + j)))
      (frame_in hC (j := 544 + j) (by omega)).1 (frame_in hC (j := 544 + j) (by omega)).2).1
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  · -- `missing`'s words
    simp only [missW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [hreg (r := 2) rfl, hv]
    · rw [Nat.zero_add, show g0 m0 23 = word m0.dmem (off (rspOf m0) 8) by simp [g0, gE]]
      exact get?_of_word (fun j hj => hmm j (by omega)) hi
    · rw [show g0 m0 24 = word m0.dmem (off (rspOf m0) 16) by simp [g0, gE],
        show off (rspOf m0) 8 + BitVec.ofNat 64 (8 + i) = off (rspOf m0) 16 + BitVec.ofNat 64 i by
          rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show 8 + (8 + i) = 16 + i by omega]]
      refine get?_of_word (fun j hj => ?_) hi
      have := hmm (8 + j) (by omega)
      rwa [show off (rspOf m0) 8 + BitVec.ofNat 64 (8 + j) = off (rspOf m0) 16 + BitVec.ofNat 64 j by
          rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show 8 + (8 + j) = 16 + j by omega]] at this
  · simp only [labW, List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only at hi ⊢
      · rw [hreg (r := 3) (b := gotAddr "malloc") (n := 8) rfl, Nat.zero_add]
        exact GotSlots.byte (pre_rt h).2.2.2.2.1 (by simp [runtimeSyms]) hi
      · rw [hreg (r := 4) (b := gotAddr "free") (n := 8) rfl, Nat.zero_add]
        exact GotSlots.byte (pre_rt h).2.2.2.2.1 (by simp [runtimeSyms]) hi
    · obtain ⟨hes, -⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
      have hr : w.r = 5 := by
        simp only [litsW, List.mem_map] at hw; obtain ⟨_, -, rfl⟩ := hw; rfl
      rw [hr, hreg (r := 5) (b := (Kraken.Labels.label! oneLabel).toBitVec) (n := 24) rfl]
      exact one_lits hes w hw i hi
    · obtain ⟨hT, -, -⟩ := hcon.2 flushesRodata (by simp)
      have hm : (lcpiLabel, wordsLE [0, 0, 8, 0]) ∈ flushesRodata := by decide
      have hb := (hT _ hm).1.1
      obtain ⟨⟨x, j⟩, hj, rfl⟩ := List.mem_map.mp hw
      obtain ⟨-, hjl, hxj⟩ := List.mem_zipIdx hj
      simp only [Nat.zero_add] at hjl hxj
      simp only at hi ⊢
      have hl : 8 * j + i < (wordsLE [0, 0, 8, 0]).length := by
        have : (wordsLE [0, 0, 8, 0]).length = 32 := by decide
        simp only [List.length_cons, List.length_nil] at hjl
        omega
      rw [hreg (r := 6) (b := (Kraken.Labels.label! lcpiLabel).toBitVec) (n := 32) rfl, hb _ hl,
        ← List.getElem?_eq_getElem hl, lcpi_bytes j (by simpa using hjl) i hi, hxj,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
      rfl

/-- **At the entry**, with the facts `P`. -/
theorem entry_at (h : LayoutLimbPre rt S σ0 e o miss m0) (hC : Ctx 544 S [] σ0 m0)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (g0 m0) m0) :
    AtLL k S σ0 m0 entry P (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  set g := g0 m0 with hg
  set env := entry.env g m0 (Host.addrOf (k + entry.ret)).toBitVec with henv
  have hreg : ∀ {r : Nat} {b : BitVec 64} {n : Nat},
      ((frB 544 m0, 552) :: (reg m0 .rdi, 24) :: (off (rspOf m0) 8, 16) :: labRegs)[r]? = some (b, n) →
        env.base r = b := fun hr =>
    Env.base_eq (env := env) (n := _) (by show (entry.toCut.regions _)[_]? = _; rw [entry_regs]; exact hr)
  have hb17 : g 17 + BitVec.ofNat 64 544 = rspOf m0 := by rw [hg, g0_17]; exact BitVec.sub_add_cancel _ _
  have hfix : Fixed m0 544 g :=
    ⟨fun r => g0_reg r, by rw [hg, g0, gE_low (by decide), entryG_low (by decide)]; rfl, hb17⟩
  refine ⟨rfl, hfix, entry_wf h hC, Cut2.match_of (fun p hp => ?_) (entry_words h hC)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => by cases hp) (fun p hp => ?_), Kept.toRel (Kept.refl _),
    SameOutside.refl _ _, fun r b n hr _ i hi => ?_, fun r hr => (by cases hr), hP⟩
  · -- the registers
    simp only [entry, Cut2.entry, Cut.entry, List.mem_map] at hp
    obtain ⟨r, -, rfl⟩ := hp
    by_cases hr : r = .rsp
    · subst hr
      show rspOf m0 = (Sym.ptr 0 ((544 : Nat) : Int)).eval env
      show rspOf m0 = env.base 0 + BitVec.ofInt 64 ((544 : Nat) : Int)
      rw [hreg (r := 0) rfl, BitVec.ofInt_natCast]
      exact (BitVec.sub_add_cancel _ _).symm
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr,
        Bool.false_eq_true, ite_false]
      split
      · rename_i j hj
        obtain ⟨n, hn⟩ := findVar_spec hj
        show m0.regs.get64 r = ((entry.toCut.regions g)[j + 1]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get]
        simp only [entry, Cut2.entry, Cut.entry, List.getElem?_cons_succ, hn, Option.map_some,
          Option.getD_some]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact (g0_reg r).symm
      · exact (g0_reg r).symm
  · -- the labels
    simp only [entry, Cut2.entry, List.mem_mapIdx] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj4 : j < 4 := by simpa [labs, gotLabs] using hj
    show env.base (1 + 2 + j) = _
    rw [show 1 + 2 + j = 3 + j by omega]
    have hl : ((frB 544 m0, 552) :: (reg m0 .rdi, 24) :: (off (rspOf m0) 8, 16) :: labRegs)[3 + j]? =
        some ((Kraken.Labels.label! (labs[j]'hj).1).toBitVec, (labs[j]'hj).2) := by
      rw [show 3 + j = j + 1 + 1 + 1 by omega]
      simp [labRegs, List.getElem?_map, List.getElem?_eq_getElem hj]
    exact hreg hl
  · -- the aliases: `missing`'s words past the frame
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show env.base 0 + BitVec.ofInt 64 ((552 : Nat) : Int) = env.base 2 + BitVec.ofInt 64 0
      rw [hreg (r := 0) rfl, hreg (r := 2) (b := off (rspOf m0) 8) (n := 16) rfl, BitVec.ofInt_natCast,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off]
      show rspOf m0 - BitVec.ofNat 64 544 + BitVec.ofNat 64 552 = _
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show -BitVec.ofNat 64 544 + BitVec.ofNat 64 552 = BitVec.ofNat 64 8 by
        decide]
    · show env.base 0 + BitVec.ofInt 64 ((560 : Nat) : Int) = env.base 2 + BitVec.ofInt 64 8
      rw [hreg (r := 0) rfl, hreg (r := 2) (b := off (rspOf m0) 8) (n := 16) rfl, BitVec.ofInt_natCast, off]
      show rspOf m0 - BitVec.ofNat 64 544 + BitVec.ofNat 64 560 = _
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
        show -BitVec.ofNat 64 544 + BitVec.ofNat 64 560 = BitVec.ofNat 64 8 + BitVec.ofInt 64 8 by decide]
  · -- the bound: `.LCPI1184_0` 32-byte aligned
    simp only [entry, Cut2.entry, List.mem_singleton] at hp
    subst hp
    show (BinOp.apply .and .W64 (env.base 6 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
    obtain ⟨hT, -, -⟩ := (pre_consts h).2 flushesRodata (by simp)
    have hm : (lcpiLabel, wordsLE [0, 0, 8, 0]) ∈ flushesRodata := by decide
    have hal := (hT _ hm).1.2
    rw [show Statement.tableAlign lcpiLabel = 32 by decide] at hal
    rw [and31_toNat, hreg (r := 6) (b := (Kraken.Labels.label! lcpiLabel).toBitVec) (n := 32) rfl,
      BitVec.ofInt_ofNat, BitVec.add_zero]
    exact Nat.lt_one_iff.mpr hal
  · -- the regions are not outer memory
    rw [show entry.toCut.regions g = _ from entry_regs] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | 1, hr => cases hr; exact (res_mine h hC hi).not_out hC
    | 2, hr => cases hr; exact (miss_mine h hC hi).not_out hC
    | j + 3, hr => exact (lab_mine h hC (List.mem_of_getElem? hr) hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
