module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Body

/-!
# `vertical::products_into`'s closure meets its contract

`kw6`: from `q3`, the last reduction and the stores of the result, then the return (`KPost`: the
result `prodX8` at RDI, memory changed only there and in the frame, the callee-saved registers).
`vertical_products_spec`: the six walks from the entry, `VerticalProductsSpec`.
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Bus.ProductsIntoClosure0 (code)

public section

theorem wordIn_spec {S : SState} {r k : Nat} {v : Sym} (h : wordIn S r k = some v) :
    ∀ t < 8, findWrite r (8 * k + t) S.mem = some (v, t) := by
  intro t ht
  unfold wordIn at h
  split at h
  · rename_i v' hv
    split at h
    · rename_i hall
      cases h
      exact beq_iff_eq.mp (List.all_eq_true.mp hall t (List.mem_range.mpr ht))
    · cases h
  · cases h

theorem stOk3 : stOk (fun h m => 12 * h + 4 * m) st3 = true := by decide

section
variable [Host] {k Sk : Nat} {m0 : MachineData}

/-- The frame lies in the scratch stack. -/
theorem frame_scratch (hf : KF Sk m0) {p : BitVec 64} (h : InRange (fb m0) 392 p) : scratch m0 Sk p := by
  have := hf.sk; have := hf.le; have := hf.top
  have h1 := rsp_sub_toNat (m0 := m0) (n := 392) (by omega)
  have h2 := rsp_sub_toNat (m0 := m0) hf.le
  have hp : (p - fb m0).toNat < 392 := h
  show (p - (rspOf m0 - BitVec.ofNat 64 Sk)).toNat < Sk
  rw [BitVec.toNat_sub] at hp ⊢
  rw [h1] at hp
  rw [h2]
  have := p.isLt
  omega

/-- **The last reduction and the return.** -/
theorem kw6 (hp : Placed code k) (hf : KF Sk m0) (hdf0 : m0.df = false) {a b c d : Fin 8 → E}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 392 (fun _ => False) kH q3
      (KP m0 (QF st3 (fun p => a p * b p) (fun p => c p * d p))) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ProverAsm.Bus.X64.ProductsInto.KPost Sk a b c d m0 st'.data) st := by
  obtain ⟨hg, ⟨hfr, hdf⟩, hq⟩ := hA.p
  refine At2.walk hp hA wQ3 (by simp [AllOf, Stop.RetOk]) ⟨fun st' hl => .done _ ?_, trivial⟩
  have hm := hl.1
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hl.2.2 okQ3
  have hw : writesWithin wQ3.S0 [(0, 0, 392), (1, 0, 192)] = true := by
    have := okQ3; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hreg := regions_of (k := k) (c := q3) (d := st.data) rfl hg
  have hsame := hm.sameOutside_within hA.wf hw
  have hrdi : (q3.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 192) := by rw [hreg]; rfl
  have hfr0 : (q3.envAt k g st.data).regions[0]? = some (fb m0, 400) := by rw [hreg]; rfl
  refine ⟨e1, e2, hm.df.trans (hdf.trans hdf0), ?_, fun p hp => ?_, e3⟩
  · refine ProverAsm.Bus.X64.ProductsInto.x8At_of fun h m i t hh hm' hi ht => ?_
    obtain ⟨e, he, h1, h2, h3⟩ := stOk_mem stOk3 hh hm'
    obtain ⟨T, hT, hv⟩ := p_val hq (envQ := q3.envAt k g st.data) rfl redOut he hi
    rw [h1] at hT
    rw [h2, h3] at hv
    have hb := hm.bytesAt_write hrdi (o := 8 * (12 * h + 4 * m + i)) (n := 8) (by omega)
      (wordIn_spec hT)
    have := hb t (by simp; exact ht)
    rw [addr_add, show 8 * (12 * h + 4 * m + i) + t = 96 * h + (32 * m + (8 * i + t)) by omega] at this
    rw [this]
    simp only [List.getElem_map, List.getElem_range, hv, Option.some.injEq]
    have hpe : pr (fun p => a p * b p) (fun p => c p * d p) (4 * h + i) =
        ProverAsm.Bus.X64.ProductsInto.prodX8 a b c d ⟨4 * h + i, by omega⟩ := by
      unfold pr at8
      rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
      rfl
    rw [hpe, lwk_eq hm']
  · have hsc : ¬InRange (fb m0) 392 p := fun h => hp (.inr (frame_scratch hf h))
    rw [hsame p fun ⟨q, hq', b', sz, hb', i1, i2⟩ => ?_]
    · exact hfr p hsc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · rw [hfr0] at hb'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb')
      apply hsc
      show (p - fb m0).toNat < 392
      rw [BitVec.toNat_sub]
      have := p.isLt
      simp only at i1 i2
      omega
    · rw [hrdi] at hb'
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb')
      apply hp
      left
      show (p - reg m0 .rdi).toNat < 192
      rw [BitVec.toNat_sub]
      have := p.isLt
      simp only at i1 i2
      omega

end

/-- **`vertical::products_into`'s closure meets its contract**, with at least its frame's 392 bytes
of stack. -/
theorem vertical_products_spec [Host] {k : Nat} (hp : Placed code k) {Sk : Nat} (hSk : 392 ≤ Sk) :
    ProverAsm.Bus.X64.ProductsInto.VerticalProductsSpec Sk := by
  intro a b c d m0 hpre
  have hf := kf_of hpre hSk
  obtain ⟨hdf0, -, -, ⟨⟨htab, -⟩, -⟩, ha, hb, hc, hd, -⟩ := hpre
  have hl : Kraken.label! ProverAsm.Bus.X64.ProductsInto.kernelLabel = Host.addrOf (k + 0) :=
    hp.label (j := 0) (by decide)
  rw [hl]
  have hA := entry_at (k := k) hf htab (P := KP m0 fun _ => True)
    ⟨fun _ _ => rfl, ⟨fun _ _ => rfl, rfl⟩, trivial⟩
  exact (kw1 hp hf ha hb hA rfl).bind fun _ ⟨_, h1⟩ => (kw2 hp hf h1).bind fun _ ⟨_, h2⟩ =>
    (kw3 hp hf hc hd h2).bind fun _ ⟨_, h3⟩ => (kw4 hp hf h3).bind fun _ ⟨_, h4⟩ =>
      (kw5 hp hf h4).bind fun _ ⟨_, h5⟩ => kw6 hp hf hdf0 h5

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
