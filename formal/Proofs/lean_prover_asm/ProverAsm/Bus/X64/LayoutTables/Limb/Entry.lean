module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `limb`: the entry cut

The entry cut for `cell = c` (`entry c`: the frame, the closure, the captures, `high`, the label regions) from
`KeccakLimbPre` (`entry_at`), with the ghosts `gE`: the entry's (`entryG`), the captures' addresses and the values
`high`, `val`, `in_odd` and `fill`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The entry's ghosts: `entryG`, the captures' bases (`GC`), and `high`, `val`, `in_odd`, `fill` (41 to 44). -/
def gE (m0 : MachineData) (cp : Caps) (hv vv iv fv : Nat) (j : Nat) : BitVec 64 :=
  if j = 37 then off (reg m0 .rsi) 8 else if j = 32 then cp.pc else if j = 33 then cp.pv
  else if j = 34 then cp.pi else if j = 35 then cp.pf else if j = 36 then off (rspOf m0) 8
  else if j = 41 then BitVec.ofNat 64 hv else if j = 42 then BitVec.ofNat 64 vv
  else if j = 43 then BitVec.ofNat 64 iv else if j = 44 then BitVec.ofNat 64 fv
  else entryG m0 640 labs j

theorem gE_low {m0 : MachineData} {cp : Caps} {hv vv iv fv j : Nat} (hj : j < 32) :
    gE m0 cp hv vv iv fv j = entryG m0 640 labs j := by
  unfold gE
  split_ifs <;> first | omega | rfl

theorem gE_gc {m0 : MachineData} {cp : Caps} {hv vv iv fv : Nat} : GC m0 cp (gE m0 cp hv vv iv fv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [gE]

end

/-- A word of `wordsLE xs` byte by byte: word `i`'s byte `t` is `byteOf xs[i] t`. -/
def LitsOk (xs : List Nat) : Prop :=
  ∀ i < xs.length, ∀ t < 8, (wordsLE xs)[8 * i + t]? = some (byteOf (BitVec.ofNat 64 (xs.getD i 0)) t)

theorem lcpi_lits : ∀ q ∈ lcpi, LitsOk q.2 := by unfold LitsOk; decide

theorem labs_lcpi : ∀ j < 12, labs[j + 2]? = (lcpi[j]?).map fun q => (q.1, 32) := by decide

/-- **A table's words**: the words `litsW r xs` of a table holding `wordsLE xs` at `a` are its bytes. -/
theorem litsW_bytes [Kraken.Labels] {d : DataMem} {a : BitVec 64} {xs : List Nat} (hb : BytesAt d a (wordsLE xs))
    (hx : LitsOk xs) {r : Nat} {env : Env} :
    ∀ w ∈ litsW r xs, ∀ i < w.n, d.get? (a + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  unfold litsW at hw
  obtain ⟨⟨x, j⟩, hj, rfl⟩ := List.mem_map.mp hw
  have hjx := List.mem_zipIdx hj
  simp only [Nat.zero_add] at hjx
  obtain ⟨-, hjl, hxj⟩ := hjx
  simp only at hi ⊢
  have hlen : 8 * j + i < (wordsLE xs).length := by
    have : (wordsLE xs).length = 8 * xs.length := by
      simp [wordsLE, List.length_flatMap, LeanVM.Protocol.KeccakHash.wordBytes]
      omega
    omega
  rw [hb _ hlen, ← List.getElem?_eq_getElem hlen, hx j hjl i hi, hxj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjl]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps} {hv vv iv fv : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) (cp : Caps) (hv vv iv fv : Nat) : Nat → BitVec 64 := gE m0 cp hv vv iv fv

theorem g0_17 : g0 m0 cp hv vv iv fv 17 = frB 640 m0 := by
  rw [g0, gE_low (by decide), entryG_low (by decide)]
  rfl

theorem g0_reg (r : Reg64) : g0 m0 cp hv vv iv fv r.idx = reg m0 r := by
  rw [g0, gE_low (by cases r <;> decide), entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 640 r

theorem g0_lab {j : Nat} (hj : j < 14) :
    g0 m0 cp hv vv iv fv (18 + j) = (Kraken.Labels.label! (labs[j]'(by rw [labs_len]; exact hj)).1).toBitVec := by
  rw [g0, gE_low (by omega)]
  unfold entryG
  rw [dite_eq_left ⟨by omega, by rw [labs_len]; omega⟩]
  simp only [Nat.add_sub_cancel_left]

/-- **The entry's regions**: the frame, the captures, the label regions. -/
theorem entry_regs {c : Nat} {high : Bool} :
    (entry c high).toCut.regions (g0 m0 cp hv vv iv fv) = (frB 640 m0, 648) :: capRegs m0 cp ++ labRegs := by
  show (entry c high).toCut.rs.map (fun p => (g0 m0 cp hv vv iv fv p.1, p.2)) = _
  have hl : (labs.mapIdx fun j q => (18 + j, q.2)).map (fun p => (g0 m0 cp hv vv iv fv p.1, p.2)) = labRegs := by
    apply List.ext_getElem (by simp [labRegs])
    intro n h1 h2
    simp only [List.length_map, List.length_mapIdx] at h1
    simp only [List.getElem_map, List.getElem_mapIdx, labRegs]
    rw [g0_lab (by rw [labs_len] at h1; exact h1)]
  simp only [entry, Cut2.entry, Cut.entry, List.map_cons, List.map_append, List.cons_append, hl]
  rw [g0_17]
  simp [g0, gE, capRegs]

theorem entry_regions {c : Nat} {high : Bool} {d : MachineData} :
    ((entry c high).envAt k (g0 m0 cp hv vv iv fv) d).regions = (frB 640 m0, 648) :: capRegs m0 cp ++ labRegs :=
  entry_regs (c := c) (high := high)

/-- The ranges besides the frame the entry's regions name: the captures and the label regions. -/
theorem rest_ok (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) :
    ∀ q ∈ capRegs m0 cp ++ labRegs, LabOk σ0 S m0 q := fun q hq =>
  (List.mem_append.mp hq).elim (cap_ok hcp q) (lab_ok h q)

/-- **The entry's environment is well formed**: only the frame writable. -/
theorem entry_wf (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hC : Ctx 640 S [] σ0 m0) {c : Nat} :
    ((entry c high).envAt k (g0 m0 cp hv vv iv fv) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 640) (by omega)
  have hro := rest_ok h hcp
  have hget : ∀ {r b n}, ((entry c high).envAt k (g0 m0 cp hv vv iv fv) m0).regions[r]? = some (b, n) →
      (r = 0 ∧ b = frB 640 m0 ∧ n = 648) ∨ (0 < r ∧ r < 21 ∧ LabOk σ0 S m0 (b, n)) := fun {r b n} hb => by
    rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact .inl ⟨rfl, rfl, rfl⟩
    | j + 1, hb =>
      have hlt : j + 1 < 21 := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        simp [capRegs, labRegs, labs, lcpi, gotLabs] at this
        omega
      exact .inr ⟨by omega, hlt, hro _ (List.mem_of_getElem? hb)⟩
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hr hne hb hb' => ?_⟩
  · rcases hget hb with ⟨-, rfl, rfl⟩ | ⟨-, -, hok⟩
    · show (frB 640 m0).toNat + 648 ≤ 2 ^ 64
      rw [hlo]; omega
    · exact hok.2.1.1
  · rcases hget hb with ⟨-, rfl, rfl⟩ | ⟨-, -, hok⟩
    · exact fun i hi => (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
    · exact hok.1
  · rcases hget hb with ⟨rfl, rfl, rfl⟩ | ⟨hpos, hlt, -⟩
    · rcases hget hb' with ⟨h0, -⟩ | ⟨-, -, hok⟩
      · exact absurd h0.symm hne
      · have := apart_frame hC hok.2.1.2
        unfold Apart at this
        simp only at this
        rw [hlo] at this
        show (rspOf m0 - BitVec.ofNat 64 640).toNat + 648 ≤ b'.toNat ∨
          b'.toNat + n' ≤ (rspOf m0 - BitVec.ofNat 64 640).toNat
        rw [hlo]
        omega
    · exact absurd (show r ∈ roR by simp only [roR, List.mem_map, List.mem_range]; exact ⟨r - 1, by omega, by omega⟩)
        hr

omit [Host] in
/-- `high`'s byte. -/
theorem high_byte (b : Bool) : UInt8.ofNat (b.toNat / 256 ^ 0) = byteOf (BitVec.ofNat 64 b.toNat) 0 := by
  cases b <;> decide

omit [Host] in
/-- `.LCPI1189_*`'s 32-byte alignment. -/
theorem lcpi_align : ∀ q ∈ lcpi, Statement.tableAlign q.1 = 32 := by decide

/-- The entry's region `j + 1`, past the frame. -/
theorem entry_get {c : Nat} {high : Bool} {d : MachineData} {j : Nat} :
    ((entry c high).envAt k (g0 m0 cp hv vv iv fv) d).regions[j + 1]? = (capRegs m0 cp ++ labRegs)[j]? := by
  rw [entry_regions]; rfl

/-- The entry's label region `7 + j`. -/
theorem entry_lab {c : Nat} {high : Bool} {d : MachineData} {j : Nat} (hj : j < 14) :
    ((entry c high).envAt k (g0 m0 cp hv vv iv fv) d).regions[7 + j]? =
      some ((Kraken.Labels.label! (labs[j]'(by rw [labs_len]; exact hj)).1).toBitVec,
        (labs[j]'(by rw [labs_len]; exact hj)).2) := by
  rw [show 7 + j = (6 + j) + 1 by omega, entry_get, List.getElem?_append_right (by simp [capRegs]),
    show 6 + j - (capRegs m0 cp).length = j by simp [capRegs]]
  simp [labRegs, List.getElem?_map, List.getElem?_eq_getElem (show j < labs.length by rw [labs_len]; exact hj)]

omit [Host] in
theorem off_add (a : BitVec 64) (x y : Nat) : off a x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The entry's words are its bytes**: the return address, the closure's words, the captures, `high` and the
label regions'. -/
theorem entry_words (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hC : Ctx 640 S [] σ0 m0) {c : Nat} (hcell : cell = c)
    {ret : BitVec 64} :
    ∀ w ∈ (entry c high).words, ∀ i < w.n,
      m0.dmem.get? (((entry c high).env (g0 m0 cp high.toNat val inOdd fill) m0 ret).base w.r + BitVec.ofNat 64
          (w.off + i)) =
        some (byteOf (w.v.eval ((entry c high).env (g0 m0 cp high.toNat val inOdd fill) m0 ret)) i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hh, -⟩ := hcp
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  set env := (entry c high).env (g0 m0 cp high.toNat val inOdd fill) m0 ret with henv
  have hreg : ∀ {r : Nat} {b : BitVec 64} {n : Nat},
      ((frB 640 m0, 648) :: capRegs m0 cp ++ labRegs)[r]? = some (b, n) → env.base r = b := fun hr =>
    Env.base_eq (env := env) (n := _) (by show ((entry c high).toCut.regions _)[_]? = _; rw [entry_regs]; exact hr)
  have hv : ∀ j, (Sym.var j).eval env = g0 m0 cp high.toNat val inOdd fill j := fun _ => rfl
  have hp : ∀ {r : Nat} {b : BitVec 64} {n : Nat},
      ((frB 640 m0, 648) :: capRegs m0 cp ++ labRegs)[r]? = some (b, n) → (Sym.ptr r 0).eval env = b :=
    fun hr => by
      show env.base _ + BitVec.ofInt 64 0 = _
      rw [hreg hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hl : ∀ x : Nat, (Sym.lit x).eval env = BitVec.ofNat 64 x := fun _ => rfl
  have hof : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  intro w hw i hi
  simp only [entry, Cut2.entry, List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hw | hw
  · -- the return address
    simp only at hi ⊢
    rw [hreg (r := 0) rfl, show (Sym.var 16).eval env = word m0.dmem (rspOf m0) from by
      rw [hv, g0, gE_low (by decide), entryG_low (by decide)]; rfl,
      BitVec.ofNat_add, ← BitVec.add_assoc, show frB 640 m0 + BitVec.ofNat 64 640 = rspOf m0 from
        BitVec.sub_add_cancel _ _]
    refine get?_of_word (fun j hj => ?_) hi
    have := (frame_ok hC (a := (rspOf m0 - BitVec.ofNat 64 640 + BitVec.ofNat 64 (640 + j)))
      (frame_in hC (j := 640 + j) (by omega)).1 (frame_in hC (j := 640 + j) (by omega)).2).1
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  · simp only [capW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · rw [hreg (r := 1) rfl, hp (r := 2) rfl, ← hof cp.pc, Nat.zero_add]
      exact bytes_of_usizeAt h1 i hi
    · rw [hreg (r := 1) rfl, hp (r := 3) rfl, ← hof cp.pv,
        show off (reg m0 .rsi) 8 + BitVec.ofNat 64 (8 + i) = off (reg m0 .rsi) 16 + BitVec.ofNat 64 i by
          rw [off_add, off_add, show 8 + (8 + i) = 16 + i by omega]]
      exact bytes_of_usizeAt h2 i hi
    · rw [hreg (r := 1) rfl, hp (r := 4) rfl, ← hof cp.pi,
        show off (reg m0 .rsi) 8 + BitVec.ofNat 64 (16 + i) = off (reg m0 .rsi) 24 + BitVec.ofNat 64 i by
          rw [off_add, off_add, show 8 + (16 + i) = 24 + i by omega]]
      exact bytes_of_usizeAt h3 i hi
    · rw [hreg (r := 1) rfl, hp (r := 5) rfl, ← hof cp.pf,
        show off (reg m0 .rsi) 8 + BitVec.ofNat 64 (24 + i) = off (reg m0 .rsi) 32 + BitVec.ofNat 64 i by
          rw [off_add, off_add, show 8 + (24 + i) = 32 + i by omega]]
      exact bytes_of_usizeAt h4 i hi
    · rw [hreg (r := 2) rfl, hl, Nat.zero_add, ← hcell]
      exact bytes_of_usizeAt h5 i hi
    · rw [hreg (r := 3) rfl, hv, Nat.zero_add]
      exact bytes_of_usizeAt h6 i hi
    · rw [hreg (r := 4) rfl, hv, Nat.zero_add]
      exact bytes_of_usizeAt h7 i hi
    · rw [hreg (r := 5) rfl, hv, Nat.zero_add]
      exact bytes_of_usizeAt h8 i hi
    · obtain rfl : i = 0 := by omega
      rw [hreg (r := 6) rfl, hl, Nat.zero_add, WordAt.byte hh (by decide)]
      exact congrArg some (high_byte high)
  · have hcon := h.2.2.2.2.2.2.2.2.2.2.1
    simp only [labW, List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only at hi ⊢
      rw [hreg (r := 7) (b := gotAddr "malloc") (n := 8) rfl, Nat.zero_add]
      exact GotSlots.byte (pre_rt h).2.2.2.2.1 (by simp [runtimeSyms]) hi
    · obtain ⟨hes, -⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
      simp only [litsW, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, Nat.zero_add] at hw
      rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢ <;>
        rw [hreg (r := 8) (b := (Kraken.Labels.label! oneLabel).toBitVec) (n := 24) rfl]
      · exact (esAt_byte hes (j := 0 + i) (by omega)).trans (one_bytes 0 (by decide) i hi)
      · exact (esAt_byte hes (j := 8 + i) (by omega)).trans (one_bytes 1 (by decide) i hi)
      · exact (esAt_byte hes (j := 16 + i) (by omega)).trans (one_bytes 2 (by decide) i hi)
    · obtain ⟨⟨q, j⟩, hqj, hw⟩ := List.mem_flatMap.mp hw
      obtain ⟨-, hjl, hq⟩ := List.mem_zipIdx hqj
      simp only [Nat.zero_add, Nat.sub_zero] at hjl hq hw
      have hqm : q ∈ lcpi := by rw [hq]; exact List.getElem_mem _
      have hm := lcpi_mem q hqm
      obtain ⟨hT, -, -⟩ := hcon.2 flushesRodata (by simp)
      obtain ⟨⟨hb, -⟩, -⟩ := hT _ hm
      have hlab : ((frB 640 m0, 648) :: capRegs m0 cp ++ labRegs)[9 + j]? =
          some ((Kraken.Labels.label! q.1).toBitVec, 32) := by
        rw [List.getElem?_append_right (by simp [capRegs]; omega), show 9 + j -
            ((frB 640 m0, 648) :: capRegs m0 cp).length =
          j + 2 by simp [capRegs]; omega]
        simp only [labRegs, List.getElem?_map]
        rw [labs_lcpi j (by simpa [lcpi] using hjl), List.getElem?_eq_getElem hjl, ← hq]
        rfl
      have hwr : w.r = 9 + j := by
        unfold litsW at hw; obtain ⟨_, -, rfl⟩ := List.mem_map.mp hw; rfl
      rw [hwr, hreg hlab]
      exact litsW_bytes (env := env) hb (lcpi_lits q hqm) w hw i hi

omit [Host] in
/-- The low five bits of a word. -/
theorem and31_toNat (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 31)).toNat = x.toNat % 32 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

/-- **At the entry** for `cell = c`, with the facts `P`. -/
theorem entry_at (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hC : Ctx 640 S [] σ0 m0) {c : Nat} (hcell : cell = c)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (g0 m0 cp high.toNat val inOdd fill) m0) :
    AtL k S σ0 m0 (entry c high) P (g0 m0 cp high.toNat val inOdd fill) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  set g := g0 m0 cp high.toNat val inOdd fill with hg
  set env := (entry c high).env g m0 (Host.addrOf (k + (entry c high).ret)).toBitVec with henv
  have hreg : ∀ {r : Nat} {b : BitVec 64} {n : Nat},
      ((frB 640 m0, 648) :: capRegs m0 cp ++ labRegs)[r]? = some (b, n) → env.base r = b := fun hr =>
    Env.base_eq (env := env) (n := _) (by show ((entry c high).toCut.regions _)[_]? = _; rw [entry_regs]; exact hr)
  have hb17 : g 17 + BitVec.ofNat 64 640 = rspOf m0 := by rw [hg, g0_17]; exact BitVec.sub_add_cancel _ _
  have hfix : Fixed m0 640 g :=
    ⟨fun r => g0_reg r, by rw [hg, g0, gE_low (by decide), entryG_low (by decide)]; rfl, hb17⟩
  have hro := rest_ok h hcp
  refine ⟨rfl, hfix, entry_wf h hcp hC, Cut2.match_of (fun p hp => ?_) (entry_words h hcp hC hcell)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => by cases hp) (fun p hp => ?_), Kept.toRel (Kept.refl _),
    SameOutside.refl _ _, fun r b n hr _ i hi => ?_, fun r hr => (by cases hr), hP⟩
  · -- the registers
    simp only [entry, List.mem_map] at hp
    obtain ⟨r, -, rfl⟩ := hp
    by_cases hr1 : r = .rsp
    · subst hr1
      show rspOf m0 = env.base 0 + BitVec.ofInt 64 ((640 : Nat) : Int)
      rw [hreg (r := 0) rfl, BitVec.ofInt_natCast]
      exact (BitVec.sub_add_cancel _ _).symm
    by_cases hr2 : r = .rsi
    · subst hr2
      show m0.regs.get64 .rsi = env.base 1 + BitVec.ofInt 64 (-8)
      rw [hreg (r := 1) rfl, off, BitVec.add_assoc,
        show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
    · simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hr1,
        show (r == Reg64.rsi) = false by cases r <;> first | rfl | exact absurd rfl hr2, Bool.false_eq_true, ite_false]
      exact (g0_reg r).symm
  · -- the labels
    simp only [entry, Cut2.entry, List.mem_mapIdx] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [labs_len] at hj
    show env.base (1 + 6 + j) = _
    rw [show 1 + 6 + j = 7 + j by omega]
    have hl : ((frB 640 m0, 648) :: capRegs m0 cp ++ labRegs)[7 + j]? =
        some ((Kraken.Labels.label! (labs[j]'(by rw [labs_len]; exact hj)).1).toBitVec,
          (labs[j]'(by rw [labs_len]; exact hj)).2) := by
      rw [List.getElem?_append_right (by simp [capRegs]), show 7 + j - ((frB 640 m0, 648) :: capRegs m0 cp).length = j
        by simp [capRegs]]
      simp [labRegs, List.getElem?_map, List.getElem?_eq_getElem (show j < labs.length by rw [labs_len]; exact hj)]
    exact hreg hl
  · -- the alias: `high`'s byte past the frame
    simp only [entry, List.mem_singleton] at hp
    subst hp
    show env.base 0 + BitVec.ofInt 64 ((648 : Nat) : Int) = env.base 6 + BitVec.ofInt 64 0
    rw [hreg (r := 0) rfl, hreg (r := 6) (b := off (rspOf m0) 8) (n := 1) rfl, BitVec.ofInt_natCast,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, off]
    show rspOf m0 - BitVec.ofNat 64 640 + BitVec.ofNat 64 648 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -BitVec.ofNat 64 640 + BitVec.ofNat 64 648 = BitVec.ofNat 64 8 by
      decide]
  · -- the bounds
    simp only [entry, Cut2.entry, bd0, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    · show (BinOp.apply .and .W64 (env.base (9 + j) + BitVec.ofInt 64 0) (BitVec.ofNat 64 31)).toNat < 1
      have hjl : j < lcpi.length := hj
      have hq := List.getElem_mem hjl
      obtain ⟨hT, -, -⟩ := h.2.2.2.2.2.2.2.2.2.2.1.2 flushesRodata (by simp)
      have hal := (hT _ (lcpi_mem _ hq)).1.2
      rw [lcpi_align _ hq] at hal
      have hlab : ((frB 640 m0, 648) :: capRegs m0 cp ++ labRegs)[9 + j]? =
          some ((Kraken.Labels.label! lcpi[j].1).toBitVec, 32) := by
        rw [List.getElem?_append_right (by simp [capRegs]; omega), show 9 + j -
            ((frB 640 m0, 648) :: capRegs m0 cp).length =
          j + 2 by simp [capRegs]; omega]
        simp only [labRegs, List.getElem?_map]
        rw [labs_lcpi j hj, List.getElem?_eq_getElem hjl]
        rfl
      rw [and31_toNat, hreg hlab, BitVec.ofInt_ofNat, BitVec.add_zero]
      exact Nat.lt_one_iff.mpr hal
  · -- the regions are not outer memory
    rw [show (entry c high).toCut.regions g = _ from entry_regs] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | j + 1, hr => exact (labOk_mine hC (hro _ (List.mem_of_getElem? hr)) hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
