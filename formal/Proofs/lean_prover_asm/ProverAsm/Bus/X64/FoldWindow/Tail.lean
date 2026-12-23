module

public import ProverAsm.Bus.X64.FoldWindow.Stream

/-!
# `fold_scalar`'s window: the slot's stream copy, its rest

`c55_step`: `memcpy` of the bytes after the loop's, to `c65`: the slot's rows at the output, one
slot more done. `c65_step`: the return when no scalars are left, else the next slot's head (`h7`),
every region new (the frame, read-only along the copy, writable again).
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 and64 ult64)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- After the slot's copy (`c65`): its rows done too. -/
def Q65 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0, B1 id m0 g ∧ Sl n m0 g k0 ∧ Done values r id base m0 (k0 + (g 44).toNat / 4) d ∧
    It id m0 (base + n) (base + k0 + (g 44).toNat / 4) (flag (g 102)) g

end

public section

theorem h7_kinds0 : kindsOk h7 ks1 0 = true := by decide +kernel

section
variable [Host] {k S Sm n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- **The rest's `memcpy`**: the slot's last bytes, to `c65`, the slot's rows at the output. -/
theorem c55_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    (hcpy : MemcpySpec Sm) (hSm : Sm + 448 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c55 (fun g d => Bs S n m0 g d ∧ Q55 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH c65 (fun g d => Bs S n m0 g d ∧ Q65 n identity values r base m0 g d) g' st' ∧
      g' 33 = g 33) st := by
  obtain ⟨hB, k0, hq, h108⟩ := hA.p
  unfold Q108 at h108
  have hf := hA.fixed
  have hsf := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  obtain ⟨e43, hle⟩ := hq.qc.sl.a_toNat hI
  have hn := hI.outOff.1
  have ho := out_apart hI
  unfold NoWrap at hn
  unfold outN at hle hn ho
  have hs4 := hq.qc.sl.four
  have h103 := hq.h103
  have h104 := hq.h104
  have hal := hI.align
  have hhd : hd g ≤ 24 * (g 44).toNat ∧ hd g ≤ 56 ∧ hd g % 8 = 0 := by unfold hd; omega
  have hcl := hq.cle
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC55 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := c55.envAt k g st.data
  have b0 : env.base 0 = g 17 := base_rs (rs := rs1) rfl (by decide)
  have hrsp : rspOf st1.data = g 17 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 (-8)) aC55.1]
    show env.base 0 + BitVec.ofInt 64 (-8) = _
    rw [b0, BitVec.sub_eq_add_neg]; rfl
  have eor : (BinOp.apply .or .W64 (g 108) (g 103)).toNat = (g 103).toNat + (g 108).toNat := by
    rw [or_add (by omega) (by omega)]; omega
  obtain ⟨D, hDdef⟩ : ∃ D, D = (g 103).toNat + (g 108).toNat := ⟨_, rfl⟩
  rw [← hDdef] at hq
  rw [← hDdef] at eor
  have hD : D + (g 104).toNat % 64 = 24 * (g 44).toNat := by omega
  have eorB : BinOp.apply .or .W64 (g 108) (g 103) = BitVec.ofNat 64 D :=
    BitVec.eq_of_toNat_eq (by rw [eor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hdi : reg st1.data .rdi = g 43 + BitVec.ofNat 64 D := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ aC55.2.1]
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (g 108) (g 103)) (g 43) = _
    rw [add64, eorB, BitVec.add_comm]
  have hsi : reg st1.data .rsi = g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 D := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ aC55.2.2.1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .add .W64 (env.base 0 + BitVec.ofInt 64 0)
      (BinOp.apply .or .W64 (g 108) (g 103))) = _
    rw [b0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, add64, add64, eorB, ← BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 96) (g 17)]
  have h48 : (g 104).toNat % 8 = 0 := by rw [h104]; omega
  have hdx : (reg st1.data .rdx).toNat = (g 104).toNat % 64 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ aC55.2.2.2]
    exact and56 h48
  have hg : gOf σcC55 env = g := funext fun i => gOf_keep rfl
  have ed : (g 104).toNat % 64 ≠ 0 → (g 43 + BitVec.ofNat 64 D).toNat = (g 43).toNat + D := fun h =>
    toNat_add_ofNat _ _ (by omega)
  have hdl : (g 104).toNat % 64 = 0 ∨ (reg m0 .rdx).toNat ≤ (g 43 + BitVec.ofNat 64 D).toNat ∧
      (g 43 + BitVec.ofNat 64 D).toNat + (g 104).toNat % 64 ≤ (reg m0 .rdx).toNat + outN n := by
    by_cases h0 : (g 104).toNat % 64 = 0
    · exact .inl h0
    · exact .inr (by rw [ed h0]; unfold outN; omega)
  have hdl' : ((rspOf m0).toNat - 440 ≤ (g 43 + BitVec.ofNat 64 D).toNat ∧
        (g 43 + BitVec.ofNat 64 D).toNat + (g 104).toNat % 64 ≤ (rspOf m0).toNat) ∨
      ((reg m0 .rdx).toNat ≤ (g 43 + BitVec.ofNat 64 D).toNat ∧
        (g 43 + BitVec.ofNat 64 D).toNat + (g 104).toNat % 64 ≤ (reg m0 .rdx).toNat + outN n) ∨
      ((g 104).toNat % 64 = 0 ∧ (g 43 + BitVec.ofNat 64 D).toNat = 0) := by
    by_cases h0 : (g 104).toNat % 64 = 0
    · by_cases hw : (g 43).toNat + D < 2 ^ 64
      · exact .inr (.inl (by rw [toNat_add_ofNat _ _ hw]; unfold outN; omega))
      · refine .inr (.inr ⟨h0, ?_⟩)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := D) (by omega)]
        have : (g 43).toNat + D = 2 ^ 64 := by omega
        rw [this]; rfl
    · exact .inr (.inl (by rw [ed h0]; unfold outN; omega))
  have hsl : (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 D).toNat = (g 17).toNat + 96 + D := by
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  refine (mstep (Q' := Q65 n identity values r base m0) hI hS hcpy hSm hA rfl rfl rfl rfl rfl rfl
    hq.qc.b1.2.1 hq.qc.b1.2.2 hm hpc rfl (.inl rfl) cC55 (by decide) hrsp (len := (g 104).toNat % 64) hdi hsi hdx
    hdl' (fun a ha => .inr ?_) ⟨by rw [hsl]; omega, by rw [hsl]; omega⟩
    (by
      unfold Apart; rw [hsl]
      rcases hdl' with h | h | h
      · omega
      · unfold outN at h; omega
      · omega)
    fun d2 hcp hch => ?_).mono fun st2 h => ⟨_, h, by rw [hg]⟩
  · rcases hdl with h0 | h
    · unfold InRange at ha; omega
    · rw [inRange_iff (by omega)] at ha
      rw [out_iff hI]; unfold outN at h ⊢; omega
  · rw [hg]
    have hnc : ∀ a, ((reg m0 .rdx).toNat ≤ a.toNat ∧ a.toNat < (g 43).toNat + D) ∨
        ((g 17).toNat + 96 ≤ a.toNat ∧ a.toNat < (g 17).toNat + 288) → d2.dmem.get? a = st.data.dmem.get? a := by
      intro a ha
      refine hch a (notCh hI hS hf hdl (ha.imp (fun h => ⟨h.1, by unfold outN; omega, fun hh => ?_⟩) id))
      rcases hdl with h0 | -
      · omega
      · rw [ed (by omega)] at hh; omega
    have hst : ∀ i < 192, d2.dmem.get? (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i) := fun i hi =>
      hnc _ (.inr (by rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega))
    have hqc := hq.qc.mem hI hS hf fun a ha => hnc a (ha.imp (fun h => ⟨h.1, by omega⟩) id)
    -- the slot's bytes copied
    have hcp' : Copied d2.dmem d2.dmem (g 43) (g 17 + BitVec.ofNat 64 96) (24 * (g 44).toNat) := by
      intro i hi
      rw [hst i (by omega)]
      by_cases hic : i < D
      · rw [hnc _ (.inl (by rw [toNat_add_ofNat _ _ (by omega)]; omega)), hq.cp i hic]
      · have ea : g 43 + BitVec.ofNat 64 i = g 43 + BitVec.ofNat 64 D + BitVec.ofNat 64 (i - D) := by
          rw [addr_add, show D + (i - D) = i by omega]
        have eb : g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 D + BitVec.ofNat 64 (i - D) =
            g 17 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i := by
          rw [addr_add, show D + (i - D) = i by omega]
        rw [ea, hcp _ (by omega), eb, lowW_keep hI hS rfl hf hB.ret hm hA.wf lC55 (by
          rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega)]
    have hL : (rowsL values r identity (base + k0) ((g 44).toNat / 4)).length = (g 44).toNat := by
      rw [rowsL_length]; omega
    have hslot : EsAt d2.dmem (g 43) (rowsL values r identity (base + k0) ((g 44).toNat / 4)) :=
      esAt_copied hqc.staged (by rw [hL]; exact hcp') (by rw [hL]; unfold NoWrap; omega)
    refine ⟨k0, hqc.b1, hqc.sl, ?_, hqc.it⟩
    unfold Done
    rw [rowsL_add]
    refine esAt_append hqc.done ?_ ?_
    · rw [rowsL_length, show 24 * (4 * k0) = 96 * k0 by omega, ← hqc.sl.a]; exact hslot
    · rw [rowsL_length, hL]; unfold NoWrap; omega

/-- **After the slot's copy**: the return when no scalars are left, else the next slot's head. -/
theorem c65_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c65 (fun g d => Bs S n m0 g d ∧ Q65 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => Ret S n identity values r base m0 st' ∨ ∃ g',
      At2 k m0 440 (Out S n m0) NoH h7 (fun g d => Bs S n m0 g d ∧ Q7 n identity values r base m0 g d) g' st' ∧
      g' 33 = g 33) st := by
  obtain ⟨hB, k0, hb1, hsl, hdone, hit⟩ := hA.p
  have hf := hA.fixed
  have hs4 := hsl.four
  have hv : ∀ i, (c65.envAt k g st.data).vars i = g i := fun _ => rfl
  have b0 := beq_lit (g 33) (show 0 < 2 ^ 64 by decide)
  have hlt := hsl.lt
  have hleft := hsl.left
  have hsz := hsl.sz
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC65 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no scalars left: the return
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, and64, eq64, b0, decide_eq_true_eq] at c1
    have hk : k0 + (g 44).toNat / 4 = n := by omega
    rw [hk] at hdone
    exact .done _ (.inl (exit_post hI hS rfl hA hm hpc xC65 hdone))
  · -- the next slot's head
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, and64, eq64, b0, decide_eq_false_iff_not] at c1
    let env := c65.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σC65) (env := env) rfl (edgeOk2_low eC65) (by decide)
    have hkp : ∀ i ∈ sG ++ itG, gOf σC65 env i = g i := gOf_keepAll rfl (by decide)
    have h25 : gOf σC65 env 25 = vA m0 := (hkp 25 (by simp [sG])).trans hb1.2.1
    have h26 : gOf σC65 env 26 = xA m0 := (hkp 26 (by simp [sG])).trans hb1.2.2
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl (edgeOk2_low eC65)
    refine .done _ (.inr ⟨_, lstep hI hS hA rfl rfl rfl rfl hm hpc (A := c65) (B := h7) (σ := σC65) (p := 0)
      (Q' := Q7 n identity values r base m0) eC65 (by decide)
      (fresh_by hI (by omega) hk0 ks1 h7_kinds0 fun j b len h => ?_) (fun _ => al0_ok rfl h27)
      (fun q hq => by cases hq) fun hk => ?_, hkp 33 (by simp [sG])⟩)
    · have hj : j < rs1.length := by
        rw [Cut.regions_get] at h
        by_contra hc'; rw [List.getElem?_eq_none (by simp [h7]; omega)] at h; cases h
      exact rs1_inK (k := k) (d := st'.data) hI hS (c := h7) rfl hfix hlb h23 h24 h27 h25 h26 j hj b len h
    · have hb1s : ∀ i ∈ b1G, i ∈ sG ++ itG := by decide
      have e44 := hkp 44 (by simp [sG])
      refine ⟨hb1.congr fun i hi => hkp i (hb1s i hi), k0 + (g 44).toNat / 4, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hkp 33 (by simp [sG])]; omega
      · rw [hkp 32 (by simp [sG]), hsl.next, hsl.a, addr_add]
        congr 2; omega
      · exact done_keep hI (by omega) (fun a ha => hk a fun h => ha (by unfold FrameW at h; omega)) (by omega) hdone
      · show It identity m0 (base + n) (base + (k0 + (g 44).toNat / 4)) (flag (g 102)) _
        rw [← Nat.add_assoc]
        exact hit.congr fun i hi => hkp i (List.mem_append_right _ hi)

end

end

end ProverAsm.Bus.X64.FoldWindow
