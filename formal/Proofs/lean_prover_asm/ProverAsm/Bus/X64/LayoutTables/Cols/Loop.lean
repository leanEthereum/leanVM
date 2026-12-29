module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Leaves

/-!
# `cols`: the loops, the entry and the return

`loop`: from the outer head of name `j` at column `i`, the walks of the two heads (`OOut`, `IOut`) reach the next cut,
by induction on the columns left and, inside, on the bytes left. `entry_at` is the entry cut; `entry_O` the edge
from it to the first outer head (`σE`), the names' words read from their table. `d_exit` is the return from the
stores: each index at its word of the result (`cols`), memory changed only there and on the scratch stack.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier ProverAsm.Runtime
open ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k S fsz n : Nat} {m0 : MachineData} {cs ns : List String} {pc pn : List (BitVec 64)}

/-! ## The loops -/

/-- **The inner loop** of name `j` at column `i`: the outer head at column `i + 1` or the next cut. -/
theorem inner_loop {O I Nx : Cut2} {PNx : (Nat → BitVec 64) → MachineData → Prop} {j i : Nat}
    (hI : ∀ kk g st, At2 k m0 fsz NoOut NoH I (PI S cs ns pc pn m0 j i kk) g st →
      Eventually (step1 Host.exe) (IOut k fsz S m0 cs ns pc pn O I Nx PNx j i kk) st) :
    ∀ x kk g st, min (colAt cs i).utf8ByteSize (nameAt ns j).utf8ByteSize - kk = x →
      At2 k m0 fsz NoOut NoH I (PI S cs ns pc pn m0 j i kk) g st →
      Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j (i + 1)) g' st') ∨
        ∃ g', At2 k m0 fsz NoOut NoH Nx PNx g' st') st := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro kk g st hx hA
    have hk := hA.p.2.2.2.2.2.2.2.1
    refine Eventually.bind (hI kk g st hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1⟩ | h | h
    · exact ih _ (by have := hA1.p.2.2.2.2.2.2.2.1; omega) (kk + 1) g1 st1 rfl hA1
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)

/-- **The loops of name `j`**: from its outer head at column `i`, the next cut. -/
theorem loop {O I Nx : Cut2} {PNx : (Nat → BitVec 64) → MachineData → Prop} {j : Nat}
    (hO : ∀ i g st, At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j i) g st →
      Eventually (step1 Host.exe) (OOut k fsz S m0 cs ns pc pn O I Nx PNx j i) st)
    (hI : ∀ i kk g st, At2 k m0 fsz NoOut NoH I (PI S cs ns pc pn m0 j i kk) g st →
      Eventually (step1 Host.exe) (IOut k fsz S m0 cs ns pc pn O I Nx PNx j i kk) st) :
    ∀ i g st, At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j i) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz NoOut NoH Nx PNx g' st') st := by
  suffices h : ∀ x i g st, cs.length - i = x → At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j i) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz NoOut NoH Nx PNx g' st') st from
    fun i g st hA => h _ i g st rfl hA
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro i g st hx hA
    have hi := hA.p.2.2.1
    have next : ∀ st', (∃ g', At2 k m0 fsz NoOut NoH O (PO S cs ns pn m0 j (i + 1)) g' st') ∨
        (∃ g', At2 k m0 fsz NoOut NoH Nx PNx g' st') →
        Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz NoOut NoH Nx PNx g' st') st' :=
      fun st' h => h.elim (fun ⟨g', hA'⟩ => ih _ (by have := hA'.p.2.2.1; omega)
          (i + 1) g' st' rfl hA') fun h => .done _ h
    refine Eventually.bind (hO i g st hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1⟩ | h | h
    · exact Eventually.bind (inner_loop (hI i) _ 0 g1 st1 rfl hA1) next
    · exact next _ (.inl h)
    · exact .done _ h

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) (fsz : Nat) : Nat → BitVec 64 := entryG m0 fsz []

/-- **The entry's regions**: the frame, the result, the names' table. -/
theorem entry_regions {d : MachineData} :
    ((entry n fsz).envAt k (g0 m0 fsz) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 8 * n), (reg m0 .rsi, 16 * n)] := by
  show [(g0 m0 fsz 17, fsz + 8), (g0 m0 fsz 5, 8 * n), (g0 m0 fsz 4, 16 * n)] = _
  rw [g0, entryG_low (by decide), entryG_low (by decide), entryG_low (by decide)]
  rw [show fixedG m0 fsz 5 = reg m0 .rdi from fixedG_reg m0 fsz .rdi,
    show fixedG m0 fsz 4 = reg m0 .rsi from fixedG_reg m0 fsz .rsi]
  rfl

omit [Host] in
theorem apart_unfold {b c : BitVec 64} {nb nc : Nat} (h : Apart b nb c nc) :
    b.toNat + nb ≤ c.toNat ∨ c.toNat + nc ≤ b.toNat := h

/-- **The entry is well formed.** -/
theorem entry_wf (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n) :
    ((entry n fsz).envAt k (g0 m0 fsz) m0).WFRo := by
  obtain ⟨hS0, hS1, hmapS⟩ := hpre.1
  obtain ⟨apN, oN⟩ := pre_ns hpre
  have oR := hpre.2.2.2.2.2.2.1
  have hmR := hpre.2.2.2.2.2.1
  rw [hn] at apN oN oR hmR
  have hlo := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  have aFN := apart_unfold (off_frame hpre.1 hfs oN)
  have aFR := apart_unfold (off_frame hpre.1 hfs oR)
  have aNR := apart_unfold apN
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) := fun i hi => by
    have := hmapS (S - fsz + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz + i) =
      rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hmapN : Mapped m0.dmem (reg m0 .rsi) (16 * n) := by rw [← hn]; exact strs_mapped hpre.2.1
  refine ⟨fun r b nb hb => ?_, fun r b nb hb => ?_, fun r r' b b' nb nb' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + _ ≤ _; rw [hlo]; omega
    | 1, hb => cases hb; exact oR.1
    | 2, hb => cases hb; exact oN.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmR
    | 2, hb => cases hb; exact hmapN
  · have hro' : r ∉ [2] := hro
    rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n) :
    At2 k m0 fsz NoOut NoH (entry n fsz)
      (fun _ d => d.df = m0.df ∧ SameOutside m0.dmem d.dmem (scratch m0 S)) (g0 m0 fsz) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2b (entry_wf hpre hfs hn) (fun _ hw => by cases hw) (fun _ _ _ _ _ _ h => h)
    (fun _ hq => by cases hq) ⟨rfl, SameOutside.refl _ _⟩

/-- **From the entry to the first outer head**: column `0`, the first name current. -/
theorem entry_O (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n) (hn0 : 0 < n)
    (hσ : ∀ j < n, sv (σE n) (40 + 2 * j) = .load 2 (16 * j) 8 ∧ sv (σE n) (41 + 2 * j) = .load 2 (16 * j + 8) 8)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz NoOut NoH (entry n fsz)
      (fun _ d => d.df = m0.df ∧ SameOutside m0.dmem d.dmem (scratch m0 S)) g st)
    {Sy : SState} (hm : Match ((entry n fsz).envAt k g st.data) Sy st'.data) {pcB : Nat} {rB : List (Reg64 × Sym)}
    {wB : List Write} (hpc : st'.pc = Host.addrOf (k + pcB))
    (hok : edgeOk2 (σE n) (entry n fsz) (oCut n fsz pcB rB wB) 2 Sy [(0, 0, fsz)] = true)
    (hcov : ((entry n fsz).dirty ++ [(0, 0, fsz)]).all (covered (σE n) [] (entry n fsz) (oCut n fsz pcB rB wB)) =
      true) :
    At2 k m0 fsz NoOut NoH (oCut n fsz pcB rB wB) (PO S cs ns pn m0 0 0) (gOf (σE n) ((entry n fsz).envAt k g st.data))
      st' := by
  obtain ⟨hdf0, hsame⟩ := hA.p
  have hj0 : 0 < ns.length := by omega
  have hc0 : 0 < cs.length := by
    obtain ⟨i, hi, -⟩ := List.getElem_of_mem (hpre.2.2.2.2.1 _ (List.getElem_mem hj0))
    omega
  -- the names' table: region 2, as at the entry
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hb : ((entry n fsz).envAt k g st.data).regions[2]? = some (reg m0 .rsi, 16 * n) := by
    show some (g 4, 16 * n) = _
    rw [h4]
  obtain ⟨-, oN⟩ := pre_ns hpre
  have hfnw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) S := by
    obtain ⟨hS0, hS1, -⟩ := hpre.1
    unfold NoWrap
    rw [rsp_sub hS0]
    omega
  have usz : ∀ {o v : Nat}, o + 8 ≤ 16 * ns.length → UsizeAt m0.dmem (off (reg m0 .rsi) o) v →
      UsizeAt st.data.dmem (off (reg m0 .rsi) o) v := fun {o v} ho h =>
    UsizeAt.of_eq h fun t ht => hsame _ fun hs => by
      have hap : Apart (reg m0 .rsi) (16 * ns.length) (rspOf m0 - BitVec.ofNat 64 S) S := by
        have := oN.2
        unfold Apart at this ⊢
        omega
      exact not_frame hap oN.1 hfnw (i := o + t) (by omega) (by rw [← addr_add]; exact hs)
  have ld : ∀ j < n, ((entry n fsz).envAt k g st.data).load 2 (16 * j) 8 = pn.getD j 0 ∧
      ((entry n fsz).envAt k g st.data).load 2 (16 * j + 8) 8 = BitVec.ofNat 64 (nameAt ns j).utf8ByteSize :=
    fun j hj => by
      obtain ⟨u0, u8, -⟩ := strs_at hpre.2.1 (i := j) (by omega)
      refine ⟨?_, load_usize hb (usz (by omega) u8)⟩
      rw [load_usize hb (usz (by omega) u0), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine to_O hpre hfs hn hA hm hpc hok hcov
    ⟨hm.df.trans hdf0, hj0, hc0, rfl, ?_, fun i h => absurd h (Nat.not_lt_zero _), fun j hj => ?_, ?_,
      fun j h => absurd h (Nat.not_lt_zero _), same_leaf hpre.1 hfs hA rfl hsame hm (edgeOk2_within hok)⟩
  · show g 3 = _
    rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx, Nat.mul_zero, off, BitVec.add_zero]
  · obtain ⟨e0, e1⟩ := hσ j (by omega)
    obtain ⟨l0, l1⟩ := ld j (by omega)
    unfold gOf
    rw [e0, e1]
    exact ⟨l0, l1⟩
  · obtain ⟨l0, l1⟩ := ld 0 hn0
    exact ⟨l0, l1⟩

/-! ## The return -/

omit [Host] in
theorem colIndex_le (cs : List String) (x : String) : colIndex cs x ≤ cs.length := List.findIdx_le_length

/-- **The return from the stores.** -/
theorem d_exit (hpre : ColsPre S cs ns pc pn m0) (hfs : fsz ≤ S) (hn : ns.length = n) {pcD : Nat}
    {rD : List (Reg64 × Sym)} {wD : List Write} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz NoOut NoH (dCut n fsz pcD rD wD) (PD S cs ns m0) g st) {Sy : SState}
    (hm : Match ((dCut n fsz pcD rD wD).envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval ((dCut n fsz pcD rD wD).envAt k g st.data)))
    (hex : exitOk fsz (dCut n fsz pcD rD wD).toCut Sy a [(0, 0, fsz), (1, 0, 8 * n)] = true)
    (hw : ∀ j < n, wrote Sy 1 (8 * j) (.var (30 + j)) = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ColsPost S cs ns m0 st'.data := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hex
  obtain ⟨hdf0, hF, hsame⟩ := hA.p
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hb1 : ((dCut n fsz pcD rD wD).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 8 * n) := by
    show some (g 5, 8 * n) = _
    rw [h5]
  have hlen : cs.length < 2 ^ 64 := by rw [← hpre.2.2.2.1]; exact (reg m0 .rcx).isLt
  refine ⟨h1, h2, h3, fun j hj => ?_, ?_, hm.df.trans hdf0⟩
  · simp only [cols, List.length_map] at hj
    have u := usize_leaf hm hb1 (off := 8 * j) (by omega) (wrote_spec (hw j (by omega)))
    simp only [cols, List.getElem_map]
    have hv : (Sym.var (30 + j)).eval ((dCut n fsz pcD rD wD).envAt k g st.data) =
        BitVec.ofNat 64 (colIndex cs ns[j]) := by
      show g (30 + j) = _
      rw [hF j hj, nameAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := colIndex_le cs ns[j]; omega)] at u
    exact u
  · refine (hsame.trans (hm.sameOutside_within hA.wf (exitOk_within hex))).mono fun p h => h.elim .inl fun h => ?_
    obtain ⟨q, hq, b, sz, hb, hq1, hq2⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨hS0, -, -⟩ := hpre.1
    rcases hq with rfl | rfl
    · have hb' : some (g 17, fsz + 8) = some (b, sz) := hb
      rw [base17 hA, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at hq1 hq2
      rw [rsp_sub (by omega)] at hq1 hq2
      refine .inl ?_
      unfold scratch InRange
      rw [BitVec.toNat_sub, rsp_sub hS0]
      have := p.isLt
      have := (rspOf m0).isLt
      omega
    · rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at hq1 hq2
      have hnw : NoWrap (reg m0 .rdi) (8 * ns.length) := hpre.2.2.2.2.2.2.1.1
      rw [hn] at hnw
      refine .inr ?_
      rw [hn, inRange_iff hnw]
      omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
