module

public import ProverAsm.Bus.X64.FoldWindow.Loop
public import ProverAsm.Witness.X64.Tramp.Stream
public import Elf.X64.Sym.Cfg.Call2

/-!
# `fold_scalar`'s window: its calls of `memcpy`

The window calls `memcpy` three times, each from a cut whose regions are `rs1` to the next with the
same regions (`mstep`): the row's 96 bytes into the slot's stage, then the slot's head and its tail
from the stage to the output. The callee's stack lies below the frame (`stackOk_call`); what it
writes is the copy's destination and its scratch, which miss the cut's regions. What the walk to
the call and the callee changed lies in the frame but its stage, the destination and the stack below
the frame (`Ch`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Witness.X64.Tramp (Copied)

@[expose] public section

/-- The bytes a call's walk and its `memcpy` may write: the frame but its stage, the copy's
destination `len` bytes from `dst`, the stack below the frame. -/
def Ch (S : Nat) (m0 : MachineData) (dst : BitVec 64) (len : Nat) (a : BitVec 64) : Prop :=
  FrameW m0 a ∨ InRange dst len a ∨ ((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 440)

end

public section

theorem ks1_blw : ∀ j < rs1.length, j ≠ 9 → (ks1.getD j .frm).apart .blw = true := by decide

theorem ks1_out : ∀ j < rs1.length, (ks1.getD j .frm).apart .out = true := by decide

section
variable [Host] {k S Sm n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **A callee's stack**, entered with RSP 8 below the frame: `Sm` bytes below it. -/
theorem stackOk_call (hI : Inp S identity values r base n m0) (hSm : Sm + 448 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrsp : (rspOf d).toNat = (rspOf m0).toNat - 448) : StackOk d Sm := by
  have := stack_facts hI
  have e : (rspOf d - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 448 - Sm := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hrsp]
  obtain ⟨-, hm⟩ := inK_facts hI (by omega) (k := .blw) (b := rspOf d - BitVec.ofNat 64 Sm) (len := Sm + 8)
    ⟨by rw [e]; omega, by rw [e]; omega⟩
  exact ⟨by omega, by omega, hm.of_kept hk⟩

/-- A callee's scratch, below RSP 8 below the frame. -/
theorem scratch_call (hI : Inp S identity values r base n m0) (hSm : Sm + 448 ≤ S) {d : MachineData}
    (hrsp : (rspOf d).toNat = (rspOf m0).toNat - 448) {a : BitVec 64} :
    scratch d Sm a ↔ (rspOf m0).toNat - 448 - Sm ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 448 := by
  have := stack_facts hI
  have e : (rspOf d - BitVec.ofNat 64 Sm).toNat = (rspOf m0).toNat - 448 - Sm := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hrsp]
  unfold scratch
  rw [inRange_iff (by rw [e]; omega), e]
  omega

/-- The frame's bytes `[lo, hi)` of a cut's are dirty at another with the same frame. -/
theorem frame_dirty {A B : Cut2} (hA0 : A.rs[0]? = some (17, 448)) (hB0 : B.rs[0]? = some (17, 448))
    (hBd : B.dirty = [(0, 0, 440)]) {g g' : Nat → BitVec 64} (h17 : g' 17 = g 17) {d d' : MachineData}
    {lo hi : Nat} (hhi : hi ≤ 440) {a : BitVec 64} (h : InLim (A.envAt k g d) [(0, lo, hi)] a) :
    InLim (B.envAt k g' d') B.dirty a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [cut_region0 hA0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [hBd]
  exact ⟨_, List.mem_singleton_self _, _, _, cut_region0 hB0, by rw [h17]; simp only at h1 ⊢; omega,
    by rw [h17]; simp only at h2 ⊢; omega⟩

/-- Region 9 of a cut whose regions are `rs1`: the callees' return slot. -/
theorem reg9 {c : Cut2} (hc : c.rs = rs1) {g : Nat → BitVec 64} {d : MachineData} {b : BitVec 64} {sz : Nat}
    (h : (c.envAt k g d).regions[9]? = some (b, sz)) : b = g 27 ∧ sz = 8 := by
  have e : (c.envAt k g d).regions[9]? = some (g 27, 8) := region_rs (rs := rs1) (by rw [hc]; rfl) (by decide)
  rw [e, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- **A walk to a call writes** the frame but its stage, and the callee's return address. -/
theorem limC_in (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {c : Cut2} (hc : c.rs = rs1)
    {g : Nat → BitVec 64} (hf : Fixed m0 440 g) (h27 : g 27 = g 17 - BitVec.ofNat 64 8) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d) limC a) :
    FrameW m0 a ∨ ((rspOf m0).toNat - 448 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 440) := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [limC, List.mem_cons, List.not_mem_nil, or_false] at hq
  have h0 : c.rs[0]? = some (17, 448) := by rw [hc]; rfl
  rcases hq with rfl | rfl | rfl
  · rw [cut_region0 h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only at h1 h2
    exact .inl (.inl (by omega))
  · rw [cut_region0 h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    simp only at h1 h2
    exact .inl (.inr (by omega))
  · obtain ⟨rfl, rfl⟩ := reg9 hc hb
    have e27 : (g 27).toNat = (rspOf m0).toNat - 448 := by
      rw [h27, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e17]; omega
    simp only at h1 h2
    exact .inr (by omega)

/-- **The frame from its stage on** is as before a walk to a call that writes it only below
(`lowW`). -/
theorem lowW_keep (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {c : Cut2} (hc : c.rs = rs1)
    {g : Nat → BitVec 64} (hf : Fixed m0 440 g) (h27 : g 27 = g 17 - BitVec.ofNat 64 8) {d d1 : MachineData}
    {Sy : SState} (hm : Match (c.envAt k g d) Sy d1) (hwf : (c.envAt k g d).WFRo) (hl : lowW Sy = true)
    {a : BitVec 64} (ha : (g 17).toNat + 96 ≤ a.toNat) : d1.dmem.get? a = d.dmem.get? a := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => ?_
  have hw' := List.all_eq_true.mp hl w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rcases hw' with ⟨hr, ho⟩ | ⟨hr, ho⟩
  · rw [hr, cut_region0 (by rw [hc]; rfl), Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    omega
  · rw [hr] at hb
    obtain ⟨rfl, rfl⟩ := reg9 hc hb
    rw [h27, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h2
    omega

/-- **A call of `memcpy`** from a cut whose regions are `rs1` to the next with the same: `len` bytes
from `src` in the frame to `dst`, in the frame (the stage, `clim`) or in the output; at `B` its facts
`Q'` from the copy and the memory the walk and the callee kept. -/
theorem mstep (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) (hcpy : MemcpySpec Sm)
    (hSm : Sm + 448 ≤ S) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH A (fun g d => Bs S n m0 g d ∧ Q g d) g st)
    (hArs : A.rs = rs1) (hBrs : B.rs = rs1) (hAd : A.dirty = [(0, 0, 440)]) (hBd : B.dirty = [(0, 0, 440)])
    (hBal : B.aliases = al1) (hBb : B.bounds = []) (h25 : g 25 = vA m0) (h26 : g 26 = xA m0)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {clim : List (Nat × Nat × Nat)} (hcl : clim = [] ∨ clim = [(0, 96, 288)])
    (hok : callOk2 σ [] [] A B 12 Sy limC clim [] = true)
    (hkeep : [18, 19, 20, 21, 22, 23, 24, 27].all (fun j => σ.lookup j == none) = true)
    (hrsp : rspOf st1.data = g 17 - BitVec.ofNat 64 8)
    {dst src : BitVec 64} {len : Nat}
    (hdi : reg st1.data .rdi = dst) (hsi : reg st1.data .rsi = src) (hdx : (reg st1.data .rdx).toNat = len)
    (hdl : ((rspOf m0).toNat - 440 ≤ dst.toNat ∧ dst.toNat + len ≤ (rspOf m0).toNat) ∨
      ((reg m0 .rdx).toNat ≤ dst.toNat ∧ dst.toNat + len ≤ (reg m0 .rdx).toNat + outN n) ∨
      (len = 0 ∧ dst.toNat = 0))
    (hdc : ∀ a, InRange dst len a → InLim (A.envAt k g st.data) clim a ∨ InRange (reg m0 .rdx) (outN n) a)
    (hsl : (rspOf m0).toNat - 440 ≤ src.toNat ∧ src.toNat + len ≤ (rspOf m0).toNat)
    (hap : Apart dst len src len)
    (hQ : ∀ d2 : MachineData, Copied st1.data.dmem d2.dmem dst src len →
      (∀ a, ¬Ch S m0 dst len a → d2.dmem.get? a = st.data.dmem.get? a) →
      Q' (gOf σ (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k m0 440 (Out S n m0) NoH B (fun g d => Bs S n m0 g d ∧ Q' g d) (gOf σ (A.envAt k g st.data)) st2)
      st1 := by
  let env := A.envAt k g st.data
  have hB := hA.p.1
  have hf := hA.fixed
  have hsf := stack_facts hI
  have hS' : 440 ≤ S := by omega
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI hS']
  have ersp : (rspOf st1.data).toNat = (rspOf m0).toNat - 448 := by
    rw [hrsp, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e17]; omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h18, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hok'
  have hso1 : ∀ a, ¬InLim env limC a → st1.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha => hm.sameOutside_within hA.wf hw a ha
  have hlimC : ∀ a, InLim env limC a →
      FrameW m0 a ∨ ((rspOf m0).toNat - 448 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 440) :=
    fun a h => limC_in hI hS hArs hf hB.ret h
  -- the copy's ranges
  have hdf : NoWrap dst len ∧ Mapped m0.dmem dst len := by
    rcases hdl with h | h | ⟨rfl, h⟩
    · exact inK_facts hI hS' (k := .frm) ⟨h.1, by omega⟩
    · exact inK_facts hI hS' (k := .out) h
    · exact ⟨by unfold NoWrap; omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hsf' := inK_facts hI hS' (k := .frm) (b := src) (len := len) ⟨hsl.1, by omega⟩
  have hdr : ∀ {a : BitVec 64}, InRange dst len a →
      ((rspOf m0).toNat - 440 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨
        InRange (reg m0 .rdx) (outN n) a := fun {a} h => by
    have hnw := hdf.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at h
    rcases hdl with h' | h' | h'
    · exact .inl (by omega)
    · exact .inr ((out_iff hI).mpr (by omega))
    · omega
  have hsc1 := fun {a : BitVec 64} => scratch_call hI hSm ersp (a := a)
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
    refine ⟨?_, stackOk_call hI hSm hk0 ersp, (hm.df).trans hB.df⟩
    unfold MemcpyPre
    dsimp only
    rw [hdi, hsi, hdx]
    have := out_apart hI
    refine ⟨stackOk_call hI (Sm := 0) (by omega) hk0 ersp, hdf.2.of_kept hk0, hsf'.2.of_kept hk0, hdf.1,
      hsf'.1, hap, ?_⟩
    unfold Apart
    rw [ersp]
    have := out_apart hI
    rcases hdl with h | h | h
    · omega
    · unfold outN at h this; omega
    · omega
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc hi (σ := σ) (res := []) (resM := []) (p := 12)
    (lim := limC) (clim := clim) (cp := []) (H' := NoH) (P' := fun g d => Bs S n m0 g d ∧ Q' g d)
    (Rc := fun a => scratch st1.data Sm a ∨ InRange (reg m0 .rdx) (outN n) a) hok fun st2 hq => ?_)
    fun st2 h => h
  obtain ⟨hcp, hso2, hkept2, hsaved⟩ := Copied.of_memcpy hq.1 (by rw [hsi, hdx]; exact hsf'.2.of_kept hk0)
    (fun j hj h => by
      rw [hdx] at hj
      rw [hdi] at h
      have := (hsc1).mp h
      have hnw := hdf.1
      unfold NoWrap at hnw
      rw [toNat_add_ofNat _ _ (by omega)] at this
      have := out_apart hI
      rcases hdl with h' | h' | h'
      · omega
      · unfold outN at h' this; omega
      · omega)
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso2
  have hg : gC σ [] [] env st2.data = gOf σ env := rfl
  -- what changed
  have hch : ∀ a, ¬Ch S m0 dst len a → st2.data.dmem.get? a = st.data.dmem.get? a := fun a ha => by
    rw [hso2 a fun h => h.elim (fun h => ha (.inr (.inl h))) fun h => ha (.inr (.inr (by
      have := hsc1.mp h; omega))), hso1 a fun h => ha ((hlimC a h).elim .inl fun h => .inr (.inr (by omega)))]
  have hchW : ∀ a, Ch S m0 dst len a → W S n m0 a := fun a h => by
    rcases h with h | h | h
    · exact .inl ((scratch_iff hI).mpr (by unfold FrameW at h; omega))
    · rcases hdr h with h | h
      · exact .inl ((scratch_iff hI).mpr (by omega))
      · exact .inr h
    · exact .inl ((scratch_iff hI).mpr (by omega))
  obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σ) (env := env) rfl h18 hkeep
  have g17 : gOf σ env 17 = g 17 := gOf_low h18 (by decide)
  refine ⟨⟨fun a ha => ?_, fun a h => ?_, fun j b len' hb t ht h => ?_, hkept2, hsaved⟩, (fun c hc => by cases hc),
    fresh2_none (by rw [hBrs]; decide), ?_, ?_, ?_, ?_⟩
  · -- the callee's writes: the destination and its scratch
    refine hso2 a fun h => ha ?_
    rcases h with h | h
    · rcases hdc a h with h | h
      · exact .inl h
      · exact .inr (.inl (.inr h))
    · exact .inr (.inl (.inl h))
  · rcases h with h | h
    · exact .inl ((Out_iff hI hS').mpr (.inl (by have := hsc1.mp h; omega)))
    · exact .inl ((Out_iff hI hS').mpr (.inr h))
  · -- the callee's footprint misses `A`'s regions
    have hj : j < rs1.length := by
      rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hArs] at hb
      by_contra hc'; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
    obtain ⟨hin, hpos⟩ := rs1_inK hI hS (c := A) (by rw [hArs]; rfl) hf hB.lb hB.c hB.f hB.ret h25 h26 j hj b len' hb
    obtain ⟨hnw, -⟩ := inK_facts hI hS' hin
    unfold NoWrap at hnw
    have hkb := kb_of hin (a := b + BitVec.ofNat 64 t) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    rcases h with h | h
    · have hs := hsc1.mp h
      by_cases h9 : j = 9
      · subst h9
        obtain ⟨rfl, rfl⟩ := reg9 hArs hb
        have e27 : (g 27).toNat = (rspOf m0).toNat - 448 := by
          rw [hB.ret, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e17]; omega
        rw [toNat_add_ofNat _ _ (by omega), e27] at hs
        omega
      · exact kb_disj hI hS' (ks1_blw j hj h9) hkb (show KB S n m0 identity values .blw _ from ⟨by omega, by omega⟩)
    · exact kb_disj hI hS' (ks1_out j hj) hkb ((out_iff hI).mp h)
  · rw [hBal, hg]
    exact al0_ok (c := B) (by rw [hBrs]; rfl) (by rw [h27])
  · rw [hBb]; intro q hq; cases hq
  · intro a h
    rcases h with h | h
    · rw [hg]
      rcases inLim_append.mp h with h | h
      · rcases inLim_append.mp h with h | h
        · rw [hAd] at h
          exact .inl (frame_dirty (by rw [hArs]; rfl) (by rw [hBrs]; rfl) hBd g17 le_rfl h)
        · obtain ⟨q, hq, rest⟩ := h
          simp only [limC, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact .inl (frame_dirty (by rw [hArs]; rfl) (by rw [hBrs]; rfl) hBd g17 (by decide)
              ⟨_, List.mem_singleton_self _, rest⟩)
          · exact .inl (frame_dirty (by rw [hArs]; rfl) (by rw [hBrs]; rfl) hBd g17 le_rfl
              ⟨_, List.mem_singleton_self _, rest⟩)
          · have := hlimC a ⟨_, by simp [limC], rest⟩
            refine .inr (.inr (.inl ((Out_iff hI hS').mpr (.inl ?_))))
            obtain ⟨b, sz, hb, h1, h2⟩ := rest
            obtain ⟨rfl, rfl⟩ := reg9 hArs hb
            have e27 : (g 27).toNat = (rspOf m0).toNat - 448 := by
              rw [hB.ret, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e17]; omega
            simp only at h1 h2
            omega
      · rcases hcl with rfl | rfl
        · obtain ⟨q, hq, -⟩ := h; cases hq
        · exact .inl (frame_dirty (by rw [hArs]; rfl) (by rw [hBrs]; rfl) hBd g17 (by decide) h)
    · exact h.elim
  · refine ⟨⟨hq.2, fun a ha => ?_, hlb, h23, h24, h27⟩, hQ st2.data hcp hch⟩
    by_cases hc : Ch S m0 dst len a
    · exact absurd (hchW a hc) ha
    · rw [hch a hc]; exact hB.mem a ha

end

end

end ProverAsm.Bus.X64.FoldWindow
