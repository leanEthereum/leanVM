module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage

/-!
# `vertical::products_into`'s closure: its entry

From `KPre`: the entry's environment is well formed (`entry_wf`: the frame, the result and the
operands apart where one of them is written), its table words are `reduceNibbles`' (`tab_bytes`),
the six buffers are 32-aligned (`entry_bounds`), and the machine is at the entry cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement

@[expose] public section

/-- The entry's label regions. -/
abbrev klabs : List (Label × Nat) := [(".LCPI311_0", 32)]

/-- No heap part of the frame. -/
abbrev kH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 392 klabs

/-- The table's address. -/
abbrev ktbl [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI311_0").toBitVec

/-- The entry's regions: the frame, the result, the four operands, the table. -/
def kregs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 392, 400), (reg m0 .rdi, 192), (reg m0 .rsi, 192), (reg m0 .rdx, 192),
    (reg m0 .rcx, 192), (reg m0 .r8, 192), (ktbl, 32)]

/-- The facts of `KPre` the entry uses, over naturals. -/
structure KF [Kraken.Labels] (Sk : Nat) (m0 : MachineData) : Prop where
  sk : 392 ≤ Sk
  le : Sk ≤ (rspOf m0).toNat
  top : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  stk : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 Sk) (Sk + 8)
  /-- The result, the operands and the table: not wrapping, off the stack, mapped, 32-aligned. -/
  buf : ∀ q ∈ (kregs m0).drop 1, q.1.toNat + q.2 ≤ 2 ^ 64 ∧
    (q.1.toNat + q.2 ≤ (rspOf m0).toNat - Sk ∨ (rspOf m0).toNat + 8 ≤ q.1.toNat) ∧
    Mapped m0.dmem q.1 q.2 ∧ q.1.toNat % 32 = 0
  /-- The result apart from the operands and the table. -/
  res : ∀ q ∈ (kregs m0).drop 2, (reg m0 .rdi).toNat + 192 ≤ q.1.toNat ∨ q.1.toNat + q.2 ≤ (reg m0 .rdi).toNat

end

public section

section
variable [Host] {k Sk : Nat} {m0 : MachineData}

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 392 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 392 r

theorem g0_18 : g0 m0 18 = ktbl := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [klabs]⟩]
  rfl

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} (hg : ∀ j < 19, g j = g0 m0 j) {d : MachineData} :
    (entry.envAt k g d).regions = kregs m0 := by
  show [(g 17, 400), (g 5, 192), (g 4, 192), (g 3, 192), (g 2, 192), (g 8, 192), (g 18, 32)] = _
  rw [hg 17 (by decide), hg 5 (by decide), hg 4 (by decide), hg 3 (by decide), hg 2 (by decide),
    hg 8 (by decide), hg 18 (by decide), g0_17, g0_18]
  rw [show (5 : Nat) = Reg64.rdi.idx from rfl, show (4 : Nat) = Reg64.rsi.idx from rfl,
    show (3 : Nat) = Reg64.rdx.idx from rfl, show (2 : Nat) = Reg64.rcx.idx from rfl,
    show (8 : Nat) = Reg64.r8.idx from rfl, g0_reg, g0_reg, g0_reg, g0_reg, g0_reg]
  rfl


omit [Host] in
theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

omit [Host] in
theorem rsp_sub_toNat {n : Nat} (h : n ≤ (rspOf m0).toNat) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

/-- **`KPre`'s facts**, over naturals. -/
theorem kf_of {a b c d : Fin 8 → E} (hpre : ProverAsm.Bus.X64.ProductsInto.KPre Sk a b c d m0)
    (hSk : 392 ≤ Sk) : KF Sk m0 := by
  obtain ⟨-, ⟨hle, htop, hstk⟩, -, ⟨htb, ⟨htm, htw, htap⟩, hta⟩, hxa, hxb, hxc, hxd, hmd, hal, hap, hapt⟩ :=
    hpre
  have hs := rsp_sub_toNat (m0 := m0) hle
  have off : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8], (reg m0 r).toNat + 192 ≤ 2 ^ 64 ∧
      ((reg m0 r).toNat + 192 ≤ (rspOf m0).toNat - Sk ∨ (rspOf m0).toNat + 8 ≤ (reg m0 r).toNat) ∧
      (reg m0 r).toNat % 32 = 0 := fun r hr => by
    obtain ⟨hal, hnw, hap⟩ := hal r hr
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [hs] at hap
    exact ⟨hnw, by omega, hal⟩
  have hx8 : ∀ {p : BitVec 64} {v : Fin 8 → E}, ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem p v →
      Mapped m0.dmem p 192 := fun h => by
    have := mapped_of_bytesAt h
    rwa [ProverAsm.Bus.X64.ProductsInto.x8Bytes_length] at this
  refine ⟨hSk, hle, htop, hstk, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [kregs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := off .rdi (by simp); exact ⟨h1, h2, hmd, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .rsi (by simp); exact ⟨h1, h2, hx8 hxa, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .rdx (by simp); exact ⟨h1, h2, hx8 hxb, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .rcx (by simp); exact ⟨h1, h2, hx8 hxc, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .r8 (by simp); exact ⟨h1, h2, hx8 hxd, h3⟩
    · have hl : (Bus.reduceNibbles ++ Bus.reduceNibbles).length = 32 := by decide
      simp only [ProverAsm.Bus.X64.ProductsInto.kernelTable] at htm htw htap hta
      rw [hl] at htm htw htap
      unfold NoWrap at htw
      unfold Apart at htap
      rw [show (stackOf m0 Sk).toNat = (rspOf m0).toNat - Sk from hs] at htap
      refine ⟨htw, ?_, htm, by simpa [tableAlign] using hta⟩
      show (Kraken.label! ".LCPI311_0").toBitVec.toNat + 32 ≤ _ ∨ _ ≤ (Kraken.label! ".LCPI311_0").toBitVec.toNat
      omega
  · simp only [kregs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := hap .rsi (by simp); unfold Apart at this; omega
    · have := hap .rdx (by simp); unfold Apart at this; omega
    · have := hap .rcx (by simp); unfold Apart at this; omega
    · have := hap .r8 (by simp); unfold Apart at this; omega
    · unfold Apart at hapt
      show (reg m0 .rdi).toNat + 192 ≤ ktbl.toNat ∨ ktbl.toNat + 32 ≤ (reg m0 .rdi).toNat
      exact hapt


theorem kregs_drop {r : Nat} {q : BitVec 64 × Nat} (h : (kregs m0)[r]? = some q) (n : Nat) (hn : n ≤ r) :
    q ∈ (kregs m0).drop n := by
  have : ((kregs m0).drop n)[r - n]? = some q := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hn]; exact h
  exact List.mem_of_getElem? this

theorem kregs_zero {q : BitVec 64 × Nat} (h : (kregs m0)[0]? = some q) :
    q = (rspOf m0 - BitVec.ofNat 64 392, 400) := by
  simp [kregs] at h; exact h.symm

/-- A byte of the frame is one of the stack's. -/
theorem frame_byte (hf : KF Sk m0) {i : Nat} (hi : i < 400) :
    rspOf m0 - BitVec.ofNat 64 392 + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 Sk + BitVec.ofNat 64 (Sk - 392 + i) := by
  have h1 := rsp_sub_toNat (m0 := m0) (n := 392) (by have := hf.sk; have := hf.le; omega)
  have h2 := rsp_sub_toNat (m0 := m0) hf.le
  have := hf.sk; have := hf.le; have := hf.top
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by rw [h1]; omega), toNat_add_ofNat _ _ (by rw [h2]; omega), h1, h2]
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hf : KF Sk m0) : (entry.envAt k (g0 m0) m0).WFRo := by
  have hr := entry_regions (k := k) (m0 := m0) (g := g0 m0) (fun _ _ => rfl) (d := m0)
  have h1 := rsp_sub_toNat (m0 := m0) (n := 392) (by have := hf.sk; have := hf.le; omega)
  have := hf.sk; have := hf.le; have := hf.top
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hro hne h h' => ?_⟩
  · rw [hr] at h
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · cases kregs_zero h; rw [h1]; omega
    · exact (hf.buf _ (kregs_drop h 1 hr1)).1
  · rw [hr] at h
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · cases kregs_zero h
      show (m0.dmem.get? _).isSome
      rw [frame_byte hf hi]
      exact hf.stk _ (by omega)
    · exact (hf.buf _ (kregs_drop h 1 hr1)).2.2.1 i hi
  · rw [hr] at h h'
    have hro' : r ∉ [2, 3, 4, 5, 6] := hro
    have hr2 : r < 2 := by
      by_contra hc
      have hlt : r < 7 := by
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
        simpa [kregs] using hlt
      apply hro'; simp; omega
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · cases kregs_zero h
      have hr' : 1 ≤ r' := by omega
      have := (hf.buf _ (kregs_drop h' 1 hr')).2.1
      dsimp only at this
      rw [h1]; omega
    · have hb := hf.buf _ (kregs_drop h 1 (le_refl _))
      have hq : b = reg m0 .rdi ∧ n = 192 := by simp [kregs] at h; exact ⟨h.1.symm, h.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hq
      rcases Nat.lt_or_ge r' 2 with hr' | hr'
      · rcases (show r' = 0 by omega) with rfl
        cases kregs_zero h'
        rw [h1]; have := hb.2.1; dsimp only at this; omega
      · exact hf.res _ (kregs_drop h' 2 hr')


omit [Host] in
/-- The table's bytes: its words `tab0`, `tab1`, twice. -/
theorem tab_bytes : ∀ w ∈ tabW, ∀ i < 8,
    (Bus.reduceNibbles ++ Bus.reduceNibbles)[w.off + i]? =
      some (byteOf (BitVec.ofNat 64 (match w.v with | .lit n => n | _ => 0)) i) := by
  decide +kernel

/-- A base 32-aligned: the bound `alignFact`'s. -/
theorem align_bound {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n))
    (h : b.toNat % 32 = 0) : ((alignFact r 32).1.eval env).toNat < (alignFact r 32).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [Env.base_eq hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **At the entry.** -/
theorem entry_at (hf : KF Sk m0) (htab : BytesAt m0.dmem ktbl (Bus.reduceNibbles ++ Bus.reduceNibbles))
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (g0 m0) m0) :
    At2 k m0 392 (fun _ => False) kH entry P (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hr := entry_regions (k := k) (m0 := m0) (g := g0 m0) (fun _ _ => rfl) (d := m0)
  have h0 := At2.entry2 (k := k) (m0 := m0) (fsz := 392) (rest := [(Reg64.rdi.idx, 192),
      (Reg64.rsi.idx, 192), (Reg64.rdx.idx, 192), (Reg64.rcx.idx, 192), (Reg64.r8.idx, 192)])
    (labs := klabs) (lw := tabW) (ret := 0) (ro := [2, 3, 4, 5, 6]) (Out := fun _ => False)
    (H := kH) (P := P) (entry_wf hf) (fun w hw i hi => ?_) (fun _ _ _ _ _ _ h => h) hP
  · refine { h0 with m := { h0.m with bounds := fun x n hx => ?_ } }
    have hx' : (x, n) ∈ alignK := hx
    simp only [alignK, List.mem_cons, List.not_mem_nil, or_false] at hx'
    have hb : ∀ r, 1 ≤ r → r < 7 → ∀ b n', (kregs m0)[r]? = some (b, n') →
        ((alignFact r 32).1.eval (entry.envAt k (g0 m0) m0)).toNat < (alignFact r 32).2 :=
      fun r h1 _ b n' h => align_bound (by rw [hr]; exact h) (hf.buf _ (kregs_drop h 1 h1)).2.2.2
    rcases hx' with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
      exact hb _ (by decide) (by decide) _ _ rfl
  · have hb := entry_label_base (fsz := 392) (rest := [(Reg64.rdi.idx, 192), (Reg64.rsi.idx, 192),
      (Reg64.rdx.idx, 192), (Reg64.rcx.idx, 192), (Reg64.r8.idx, 192)]) (labs := klabs) (lw := tabW)
      (ret := 0) (ro := [2, 3, 4, 5, 6]) (bd := []) (m0 := m0) (k := k) (j := 0) (by decide)
    have hw6 : w.r = 6 := by simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> rfl
    have hn8 : w.n = 8 := by simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> rfl
    rw [hw6]
    rw [hn8] at hi
    have hbyte := tab_bytes w hw i hi
    have hlen : w.off + i < (Bus.reduceNibbles ++ Bus.reduceNibbles).length := by
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hbyte; exact hlt
    have hv : w.v.eval ((Cut2.entry 392 [(Reg64.rdi.idx, 192), (Reg64.rsi.idx, 192),
        (Reg64.rdx.idx, 192), (Reg64.rcx.idx, 192), (Reg64.r8.idx, 192)] klabs tabW 0
        [2, 3, 4, 5, 6]).envAt k (entryG m0 392 klabs) m0) =
        BitVec.ofNat 64 (match w.v with | .lit n => n | _ => 0) := by
      simp only [tabW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rfl
    rw [hv]
    have hb6 : ((Cut2.entry 392 [(Reg64.rdi.idx, 192), (Reg64.rsi.idx, 192), (Reg64.rdx.idx, 192),
        (Reg64.rcx.idx, 192), (Reg64.r8.idx, 192)] klabs tabW 0 [2, 3, 4, 5, 6]).envAt k
        (entryG m0 392 klabs) m0).base 6 = ktbl := hb
    rw [hb6]
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hbyte
    rw [htab _ hlt, heq]
    rfl

end

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
