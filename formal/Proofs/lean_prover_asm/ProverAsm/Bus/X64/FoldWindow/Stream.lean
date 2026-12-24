module

public import ProverAsm.Bus.X64.FoldWindow.Copy

/-!
# `fold_scalar`'s window: the slot's stream copy, its loop

`c348_step`: after the head, the loop (`c360`) when 64 bytes are left after it, else the rest
(`c55`). `c360_step`: the loop's 64 bytes, the stage's at the offset (region 13) to the output's
(region 12), then the loop again or the rest. Along the loop the output's copied bytes grow by 64
(`QK.add64`); the rows done before the slot and the stage keep their bytes (`QK.mem`).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 and64 ult64)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

public section

/-- The head is to a 64-byte boundary when 64 bytes are left after it. -/
theorem hd_al {g : Nat → BitVec 64} (h : hd g + 64 ≤ 24 * (g 44).toNat) : ((g 43).toNat + hd g) % 64 = 0 := by
  unfold hd at *; omega

/-- **The aliases of the loop**: the callees' return slot, the destination's 64 bytes from RCX and
RSI, the stage's from RDX. -/
theorem c360_al [Kraken.Labels] [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h27 : g 27 = g 17 - BitVec.ofNat 64 8) (a105 : g 109 + g 107 = g 105)
    (a111 : g 111 + g 107 = g 105 + 32#64) (a110 : g 110 + g 107 = g 106 + 32#64) :
    ∀ q ∈ c360.aliases, q.1.eval (c360.envAt k g d) = (c360.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [show c360.aliases = [(.ptr 0 (-8), 9, 0), (.bin .add .W64 (.var 109) (.var 107), 12, 0),
    (.bin .add .W64 (.var 111) (.var 107), 12, 32), (.bin .add .W64 (.var 110) (.var 107), 13, 32)] from rfl] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show (c360.envAt k g d).base 0 + BitVec.ofInt 64 (-8) = (c360.envAt k g d).base 9 + BitVec.ofInt 64 0
    rw [base_rs (rs := c360.rs) rfl (by decide), base_rs (rs := c360.rs) rfl (by decide)]
    show g 17 + BitVec.ofInt 64 (-8) = g 27 + 0#64
    rw [h27, BitVec.add_zero, BitVec.sub_eq_add_neg]
    rfl
  · show BinOp.apply .add .W64 (g 109) (g 107) = (c360.envAt k g d).base 12 + BitVec.ofInt 64 0
    rw [add64, base_rs (rs := c360.rs) rfl (by decide), show c360.rs[12].1 = 105 from rfl, a105,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g 111) (g 107) = (c360.envAt k g d).base 12 + BitVec.ofInt 64 32
    rw [add64, base_rs (rs := c360.rs) rfl (by decide), show c360.rs[12].1 = 105 from rfl, a111]; rfl
  · show BinOp.apply .add .W64 (g 110) (g 107) = (c360.envAt k g d).base 13 + BitVec.ofInt 64 32
    rw [add64, base_rs (rs := c360.rs) rfl (by decide), show c360.rs[13].1 = 106 from rfl, a110]; rfl

/-- The loop's bound: the destination's 64 bytes 32-aligned. -/
theorem c360_bd [Kraken.Labels] [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : (g 105).toNat % 32 = 0) :
    ∀ q ∈ c360.bounds, (q.1.eval (c360.envAt k g d)).toNat < q.2 := by
  intro q hq
  simp only [c360, List.mem_singleton] at hq
  subst hq
  exact ProductsInto.Kernel.align_bound (region_rs (rs := c360.rs) rfl (by decide)) h

section
variable [Host] {k S Sm n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **The loop's regions are of their kinds**: `rs1`'s, the output's 64 bytes, the stage's. -/
theorem c360_inK (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {g : Nat → BitVec 64}
    (hf : Fixed m0 440 g) (hlb : ∀ j < 5, g (18 + j) = lab (labs.getD j default).1) (h23 : g 23 = cA m0)
    (h24 : g 24 = fA m0) (h27 : g 27 = g 17 - BitVec.ofNat 64 8) (h25 : g 25 = vA m0) (h26 : g 26 = xA m0)
    (h12 : InK S n m0 identity values .out (g 105) 64) (h13 : InK S n m0 identity values .frm (g 106) 64) :
    ∀ q b len, (c360.regions g)[q]? = some (b, len) → InK S n m0 identity values (ksL.getD q .frm) b len ∧ 0 < len := by
  intro q b len h
  have hq : q < 14 := by
    rw [Cut.regions_get] at h
    by_contra hc; rw [List.getElem?_eq_none (by simp [c360, rs1, rs0]; omega)] at h; cases h
  rcases Nat.lt_or_ge q 12 with hq' | hq'
  · have := rs1_inK (k := 0) (d := m0) hI hS (c := c360) rfl hf hlb h23 h24 h27 h25 h26 q hq' b len h
    rwa [show ksL.getD q .frm = ks1.getD q .frm by
      simp only [ksL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [ks1, ks0]; omega : q < ks1.length)]]
  · have h' : (c360.regions g)[q]? = some (g (c360.rs[q]'(by simp [c360, rs1, rs0]; omega)).1,
        (c360.rs[q]'(by simp [c360, rs1, rs0]; omega)).2) := by
      rw [Cut.regions_get, List.getElem?_eq_getElem]; rfl
    rw [h', Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hq2 : q = 12 ∨ q = 13 := by omega
    rcases hq2 with rfl | rfl
    · exact ⟨h12, show 0 < 64 by decide⟩
    · exact ⟨h13, show 0 < 64 by decide⟩

/-- **QK's memory**: the output to the copied bytes' end and the stage. -/
theorem QK.mem (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {k0 c : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : QK n identity values r base m0 k0 g d c) (hf : Fixed m0 440 g)
    (hk : ∀ a, ((reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (g 43).toNat + c) ∨
      ((g 17).toNat + 96 ≤ a.toNat ∧ a.toNat < (g 17).toNat + 288) → d'.dmem.get? a = d.dmem.get? a) :
    QK n identity values r base m0 k0 g d' c := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := h.qc.sl.a_toNat hI
  have hn := hI.outOff.1
  unfold NoWrap at hn
  unfold outN at hle hn
  have hcl := h.cle
  have hs4 := h.qc.sl.four
  refine ⟨h.qc.mem hI hS hf fun a ha => hk a (ha.imp (fun h => ⟨h.1, by omega⟩) id), h.h103, h.h104,
    fun i hi => ?_, h.cle⟩
  rw [hk _ (.inl (by rw [toNat_add_ofNat _ _ (by omega)]; omega)), h.cp i hi,
    hk _ (.inr (by rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega))]

/-- **QK's memory** through a change only on the frame but its stage. -/
theorem QK.memW (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {k0 c : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : QK n identity values r base m0 k0 g d c) (hf : Fixed m0 440 g)
    (hk : ∀ a, ¬FrameW m0 a → d'.dmem.get? a = d.dmem.get? a) : QK n identity values r base m0 k0 g d' c := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := h.qc.sl.a_toNat hI
  have ho := out_apart hI
  unfold outN at hle ho
  have hcl := h.cle
  refine h.mem hI hS hf fun a ha => hk a fun hw => ?_
  unfold FrameW at hw
  omega

/-- **After the head**: the loop when 64 bytes are left after it, else the rest. -/
theorem c348_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c348 (fun g d => Bs S n m0 g d ∧ Q348 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 440 (Out S n m0) NoH c55 (fun g d => Bs S n m0 g d ∧ Q55 n identity values r base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH c360 (fun g d => Bs S n m0 g d ∧ Q360 n identity values r base m0 g d) g' st') ∧
      g' 33 = g 33) st := by
  obtain ⟨hB, k0, hq⟩ := hA.p
  have hf := hA.fixed
  have hsf := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := hq.qc.sl.a_toNat hI
  have hn := hI.outOff.1
  unfold NoWrap at hn
  unfold outN at hle hn
  have hs4 := hq.qc.sl.four
  have h103 := hq.h103
  have h104 := hq.h104
  have hal := hI.align
  have hhd : hd g ≤ 24 * (g 44).toNat ∧ hd g ≤ 56 := by unfold hd; omega
  have hv : ∀ i, (c348.envAt k g st.data).vars i = g i := fun _ => rfl
  have b0 := beq_lit (BinOp.apply .and .W64 (g 104) (BitVec.ofNat 64 18446744073709551552)) (show 0 < 2 ^ 64 by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC348 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no 64 bytes after the head: the rest
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, eq64, b0, decide_eq_true_eq, m64_toNat] at c1
    let env := c348.envAt k g st.data
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σC348t) (env := env) rfl (edgeOk2_low eC348t) (by decide)
    have hkp : ∀ i ∈ sG ++ itG ++ [102, 103, 104], gOf σC348t env i = g i := gOf_keepAll rfl (by decide)
    have e108 : (gOf σC348t env 108).toNat = (g 104).toNat - (g 104).toNat % 64 := m64_toNat (g 104)
    refine .done _ ⟨_, .inl (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := c348) (B := c55) (σ := σC348t) (p := 12)
      (Q' := Q55 n identity values r base m0) eC348t (by decide) (fresh2_none (by decide)) (fun _ => al0_ok rfl h27)
      (fun q hq => by cases hq) fun hk => ?_), hkp 33 (by simp [sG])⟩
    refine ⟨k0, ?_, by unfold Q108; rw [e108, hkp 104 (by simp)]⟩
    rw [e108, c1, Nat.add_zero, hkp 103 (by simp)]
    exact (hq.memW hI hS hf hk).congr hkp
  · -- the loop
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, eq64, b0, decide_eq_false_iff_not, m64_toNat] at c1
    let env := c348.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σC348l) (env := env) rfl (edgeOk2_low eC348l) (by decide)
    have hkp : ∀ i ∈ sG ++ itG ++ [102, 103, 104], gOf σC348l env i = g i := gOf_keepAll rfl (by decide)
    have e108 : (gOf σC348l env 108).toNat = (g 104).toNat - (g 104).toNat % 64 := m64_toNat (g 104)
    have e107 : gOf σC348l env 107 = 0#64 := rfl
    have b0' : env.base 0 = g 17 := base_rs (rs := rs1) rfl (by decide)
    have hL : hd g + 64 ≤ 24 * (g 44).toNat := by omega
    have e105 : (gOf σC348l env 105).toNat = (g 43).toNat + hd g := by
      show (BinOp.apply .add .W64 (g 43) (g 103)).toNat = _
      rw [add64, add_toNat (by rw [h103]; omega), h103]
    have e106 : (gOf σC348l env 106).toNat = (g 17).toNat + 96 + hd g := by
      show (BinOp.apply .add .W64 (g 103) (env.base 0 + BitVec.ofInt 64 96)).toNat = _
      rw [add64, b0', show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl,
        add_toNat (by rw [toNat_add_ofNat _ _ (by omega), h103]; omega), toNat_add_ofNat _ _ (by omega), h103]
      omega
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl (edgeOk2_low eC348l)
    have hb1 := hq.qc.b1
    refine .done _ ⟨_, .inr (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := c348) (B := c360) (σ := σC348l) (p := 12)
      (Q' := Q360 n identity values r base m0) eC348l (by decide)
      (fresh_by hI (by omega) hk0 ksL c360_kinds (c360_inK hI hS hfix hlb h23 h24 h27
        ((hkp 25 (by simp [sG])).trans hb1.2.1) ((hkp 26 (by simp [sG])).trans hb1.2.2)
        ⟨by rw [e105]; omega, by rw [e105]; unfold outN; omega⟩ ⟨by rw [e106]; omega, by rw [e106]; omega⟩))
      (fun _ => c360_al h27 ?_ ?_ ?_) (c360_bd (by rw [e105]; have := hd_al hL; omega)) fun hk => ?_), hkp 33 (by simp [sG])⟩
    · rw [e107, BitVec.add_zero]; rfl
    · rw [e107, BitVec.add_zero]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (g 103) (g 43)) =
        BinOp.apply .add .W64 (g 43) (g 103) + 32#64
      rw [add64, add64, add64, BitVec.add_comm (g 103)]
      exact BitVec.add_comm _ _
    · rw [e107, BitVec.add_zero]
      show BinOp.apply .add .W64 (g 103) (env.base 0 + BitVec.ofInt 64 128) =
        BinOp.apply .add .W64 (g 103) (env.base 0 + BitVec.ofInt 64 96) + 32#64
      rw [add64, add64, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · refine ⟨k0, ?_, by unfold Q108; rw [e108, hkp 104 (by simp)], by rw [e107]; rfl, by rw [e107, e108, BitVec.toNat_ofNat]; omega,
        by rw [e107, BitVec.add_zero]; rfl, ?_, ?_, ?_, ?_⟩
      · rw [e107, hkp 103 (by simp), BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
        exact (hq.memW hI hS hf hk).congr hkp
      · rw [e107, BitVec.add_zero]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (g 103) (g 43)) =
          BinOp.apply .add .W64 (g 43) (g 103) + 32#64
        rw [add64, add64, add64, BitVec.add_comm (g 103)]
        exact BitVec.add_comm _ _
      · rw [e107, BitVec.add_zero]
        show BinOp.apply .add .W64 (g 103) (env.base 0 + BitVec.ofInt 64 128) =
          BinOp.apply .add .W64 (g 103) (env.base 0 + BitVec.ofInt 64 96) + 32#64
        rw [add64, add64, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      · rw [e105, e107, hkp 43 (by simp [sG]), hkp 103 (by simp), h103, BitVec.toNat_ofNat]; omega
      · rw [e106, e107, hkp 17 (by simp [sG]), hkp 103 (by simp), h103, BitVec.toNat_ofNat]; omega

/-- **The loop's walk** writes only the destination's 64 bytes (region 12): the stage's (region 13). -/
theorem c360_mem {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c360 P g st) (hm : Match (c360.envAt k g st.data) wC360.S0 st'.data) :
    (∀ a, ¬((g 105).toNat ≤ a.toNat ∧ a.toNat < (g 105).toNat + 64) → st'.data.dmem.get? a = st.data.dmem.get? a) ∧
    ∀ q < 64, st'.data.dmem.get? (g 105 + BitVec.ofNat 64 q) = st.data.dmem.get? (g 106 + BitVec.ofNat 64 q) := by
  have h12 : (c360.envAt k g st.data).regions[12]? = some (g 105, 64) := region_rs (rs := c360.rs) rfl (by decide)
  have h13 : (c360.envAt k g st.data).regions[13]? = some (g 106, 64) := region_rs (rs := c360.rs) rfl (by decide)
  refine ⟨fun a ha => hm.get?_mem0_ro hA.wf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => ha ?_, fun q hq => ?_⟩
  · have hw' := List.all_eq_true.mp wC360_r12 w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
    rw [hw'.1, h12, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    omega
  · rw [hm.mem 12 (g 105) 64 h12 q hq]
    have hw := List.all_eq_true.mp wC360_cp q (List.mem_range.mpr hq)
    rw [beq_iff_eq] at hw
    unfold memByte
    rw [hw]
    show some (Sym.byteOf ((c360.envAt k g st.data).load 13 (8 * (q / 8)) 8) (q % 8)) = _
    rw [byteOf_load (by omega) le_rfl, Env.base_eq h13, show 8 * (q / 8) + q % 8 = q by omega]
    have hmp := hA.wf.mapped 13 (g 106) 64 h13 q hq
    revert hmp
    show ((st.data.dmem.get? (g 106 + BitVec.ofNat 64 q)).isSome = true →
      some ((st.data.dmem.get? (g 106 + BitVec.ofNat 64 q)).getD 0) = st.data.dmem.get? (g 106 + BitVec.ofNat 64 q))
    cases st.data.dmem.get? (g 106 + BitVec.ofNat 64 q) <;> simp

/-- **The loop's 64 bytes copied**: the stage's at the offset to the output's. -/
theorem QK.add64 (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {k0 c : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : QK n identity values r base m0 k0 g d c) (hf : Fixed m0 440 g)
    (h105 : (g 105).toNat = (g 43).toNat + c) (h106 : (g 106).toNat = (g 17).toNat + 96 + c)
    (hc : c + 64 ≤ 24 * (g 44).toNat)
    (hk : ∀ a, ¬((g 105).toNat ≤ a.toNat ∧ a.toNat < (g 105).toNat + 64) → d'.dmem.get? a = d.dmem.get? a)
    (hcp : ∀ q < 64, d'.dmem.get? (g 105 + BitVec.ofNat 64 q) = d.dmem.get? (g 106 + BitVec.ofNat 64 q)) :
    QK n identity values r base m0 k0 g d' (c + 64) := by
  have := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := h.qc.sl.a_toNat hI
  have hn := hI.outOff.1
  have ho := out_apart hI
  unfold NoWrap at hn
  unfold outN at hle hn ho
  have hs4 := h.qc.sl.four
  have hst : ∀ i < 192, d'.dmem.get? (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) =
      d.dmem.get? (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) := fun i hi =>
    hk _ (by rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega)
  refine ⟨h.qc.mem hI hS hf fun a ha => hk a (by omega), h.h103, h.h104, fun i hi => ?_, by omega⟩
  by_cases hic : i < c
  · rw [hk _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), h.cp i hic, hst i (by omega)]
  · have ea : g 43 + BitVec.ofNat 64 i = g 105 + BitVec.ofNat 64 (i - c) := BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
    have eb : g 106 + BitVec.ofNat 64 (i - c) = g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), addr_add, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [ea, hcp _ (by omega), eb, hst i (by omega)]

/-- **The loop**: its 64 bytes, then the loop again while 64 more fit, else the rest. -/
theorem c360_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c360 (fun g d => Bs S n m0 g d ∧ Q360 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      ((At2 k m0 440 (Out S n m0) NoH c360 (fun g d => Bs S n m0 g d ∧ Q360 n identity values r base m0 g d) g' st' ∧
        g' 108 = g 108 ∧ (g' 107).toNat = (g 107).toNat + 64) ∨
      At2 k m0 440 (Out S n m0) NoH c55 (fun g d => Bs S n m0 g d ∧ Q55 n identity values r base m0 g d) g' st') ∧
      g' 33 = g 33) st := by
  obtain ⟨hB, k0, hq, h108, h107m, h107, a105, a111, a110, e105, e106⟩ := hA.p
  have hf := hA.fixed
  have hsf := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := hq.qc.sl.a_toNat hI
  have hn := hI.outOff.1
  unfold NoWrap at hn
  unfold outN at hle hn
  have hs4 := hq.qc.sl.four
  have h103 := hq.h103
  have h104 := hq.h104
  have hal := hI.align
  have hhd : hd g ≤ 24 * (g 44).toNat ∧ hd g ≤ 56 := by unfold hd; omega
  unfold Q108 at h108
  have hL : (g 103).toNat + (g 107).toNat + 64 ≤ 24 * (g 44).toNat := by omega
  have hv : ∀ i, (c360.envAt k g st.data).vars i = g i := fun _ => rfl
  have hlim : ∀ a, InLim (c360.envAt k g st.data) limO a →
      InLim (c360.envAt k g st.data) [(0, 0, 440)] a ∨ InRange (reg m0 .rdx) (outN n) a := by
    rintro a ⟨q, hq', b, sz, hb, h1, h2⟩
    simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    · rw [region_rs (rs := c360.rs) rfl (by decide), Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [show c360.rs[12].1 = 105 from rfl] at h1 h2
      simp only at h1 h2
      exact .inr ((out_iff hI).mpr (by unfold outN; omega))
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC360 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- 64 more fit: the loop again
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, ult64, add64, decide_eq_true_eq] at c1
    rw [BitVec.add_comm, toNat_add_ofNat _ _ (by omega)] at c1
    obtain ⟨m1, m2⟩ := c360_mem hA hm
    have hq' := hq.add64 hI hS hf (by rw [e105]; omega) (by rw [e106]; omega) hL m1 m2
    let env := c360.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σC360l) (env := env) rfl (edgeOk2_low eC360l) (by decide)
    have hkp : ∀ i ∈ sG ++ itG ++ [102, 103, 104, 108, 109, 110, 111], gOf σC360l env i = g i :=
      gOf_keepAll rfl (by decide)
    have s64 : ∀ i, gOf σC360l env i = BinOp.apply .add .W64 (BitVec.ofNat 64 64) (g i) →
        gOf σC360l env i = g i + BitVec.ofNat 64 64 := fun i h => by rw [h, add64, BitVec.add_comm]
    have f107 := s64 107 rfl
    have f105 := s64 105 rfl
    have f106 := s64 106 rfl
    have e107' : (gOf σC360l env 107).toNat = (g 107).toNat + 64 := by rw [f107, toNat_add_ofNat _ _ (by omega)]
    have e105' : (gOf σC360l env 105).toNat = (g 105).toNat + 64 := by rw [f105, toNat_add_ofNat _ _ (by omega)]
    have e106' : (gOf σC360l env 106).toNat = (g 106).toNat + 64 := by rw [f106, toNat_add_ofNat _ _ (by omega)]
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl (edgeOk2_low eC360l)
    have hb1 := hq.qc.b1
    have hm64 : ((g 43).toNat + hd g) % 64 = 0 := hd_al (by omega)
    have a1 : ∀ x : BitVec 64, x + (g 107 + BitVec.ofNat 64 64) = x + g 107 + BitVec.ofNat 64 64 := fun x => by
      rw [BitVec.add_assoc]
    refine .done _ ⟨_, .inl ⟨fstep hI hS hA rfl rfl rfl rfl hm hpc (A := c360) (B := c360) (σ := σC360l) (p := 12)
      (Q' := Q360 n identity values r base m0) eC360l (by decide) hlim
      (fresh_by hI (by omega) hk0 ksL c360_kinds (c360_inK hI hS hfix hlb h23 h24 h27
        ((hkp 25 (by simp [sG])).trans hb1.2.1) ((hkp 26 (by simp [sG])).trans hb1.2.2)
        ⟨by rw [e105']; omega, by rw [e105']; unfold outN; omega⟩ ⟨by rw [e106']; omega, by rw [e106']; omega⟩))
      (fun _ => c360_al h27 ?_ ?_ ?_) (c360_bd (by rw [e105']; omega)) ?_, hkp 108 (by simp), e107'⟩,
      hkp 33 (by simp [sG])⟩
    · rw [hkp 109 (by simp), f107, f105, a1, a105]
    · rw [hkp 111 (by simp), f107, f105, a1, a111, BitVec.add_assoc, BitVec.add_comm 32#64, ← BitVec.add_assoc]
    · rw [hkp 110 (by simp), f107, f106, a1, a110, BitVec.add_assoc, BitVec.add_comm 32#64, ← BitVec.add_assoc]
    · refine ⟨k0, ?_, by unfold Q108; rw [hkp 108 (by simp), hkp 104 (by simp)]; exact h108, by rw [e107']; omega,
        by rw [e107', hkp 108 (by simp)]; omega, by rw [hkp 109 (by simp), f107, f105, a1, a105], ?_, ?_, ?_, ?_⟩
      · rw [e107', hkp 103 (by simp), ← Nat.add_assoc]
        have hsub : ∀ i ∈ sG ++ itG ++ [102, 103, 104], i ∈ sG ++ itG ++ [102, 103, 104, 108, 109, 110, 111] := by
          decide
        exact hq'.congr fun i hi => hkp i (hsub i hi)
      · rw [hkp 111 (by simp), f107, f105, a1, a111, BitVec.add_assoc, BitVec.add_comm 32#64, ← BitVec.add_assoc]
      · rw [hkp 110 (by simp), f107, f106, a1, a110, BitVec.add_assoc, BitVec.add_comm 32#64, ← BitVec.add_assoc]
      · rw [e105', e107', hkp 43 (by simp [sG]), hkp 103 (by simp), e105]; omega
      · rw [e106', e107', hkp 17 (by simp [sG]), hkp 103 (by simp), e106]; omega
  · -- the loop's end: the rest
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, ult64, add64, decide_eq_false_iff_not, Nat.not_lt] at c1
    rw [BitVec.add_comm, toNat_add_ofNat _ _ (by omega)] at c1
    obtain ⟨m1, m2⟩ := c360_mem hA hm
    have hq' := hq.add64 hI hS hf (by rw [e105]; omega) (by rw [e106]; omega) hL m1 m2
    let env := c360.envAt k g st.data
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σC360t) (env := env) rfl (edgeOk2_low eC360t) (by decide)
    have hg : gOf σC360t env = g := funext fun i => gOf_keep rfl
    refine .done _ ⟨_, .inr (fstep hI hS hA rfl rfl rfl rfl hm hpc (A := c360) (B := c55) (σ := σC360t) (p := 12)
      (Q' := Q55 n identity values r base m0) eC360t (by decide) hlim (fresh2_none (by decide))
      (fun _ => al0_ok rfl h27) (fun q hq => by cases hq) ?_), by rw [hg]⟩
    rw [hg]
    refine ⟨k0, ?_, h108⟩
    rw [show (g 103).toNat + (g 108).toNat = (g 103).toNat + (g 107).toNat + 64 by omega]
    exact hq'

end

end

end ProverAsm.Bus.X64.FoldWindow
