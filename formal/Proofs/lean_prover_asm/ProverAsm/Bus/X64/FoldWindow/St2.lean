module

public import ProverAsm.Bus.X64.FoldWindow.RowStep
public import ProverAsm.Bus.X64.FoldWindow.Call

/-!
# `fold_scalar`'s window: a row staged

`st2_step`: `memcpy` of the row's 96 bytes at the frame's 296 to the stage's next half, to `c304`:
one more row staged, the iterator past it, the slot's scalars left (ghost 45) four fewer.
`c304_step`: back to the next half's head (`h8`) while the slot has scalars left, else to the slot's
copy (`c328`), its rows staged whole.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 and64)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- After a row's `memcpy` (`c304`): `j` of the slot's rows staged, the slot's scalars left (ghost
45, maybe none), the stage's next half (46), the iterator at the next row, its flag in RBX (102). -/
def Q304 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, B1 id m0 g ∧ Sl n m0 g k0 ∧ (g 45).toNat + 4 * j = (g 44).toNat ∧
    g 46 = g 17 + BitVec.ofNat 64 (96 + 96 * j) ∧ Done values r id base m0 k0 d ∧
    Staged values r id g (base + k0) j d ∧ It id m0 (base + n) (base + k0 + j) (flag (g 102)) g

/-- At the slot's copy (`c328`): its rows staged whole, the iterator's flag in RBX (ghost 102). -/
def Q328 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0, QC n id values r base m0 k0 (flag (g 102)) g d

end

public section

/-- **Scalars from their limbs' bytes.** -/
theorem esAt_of_lwk {d : DataMem} {a : BitVec 64} {xs : List E} (hnw : NoWrap a (24 * xs.length))
    (h : ∀ e < xs.length, ∀ m < 3, ∀ t < 8,
      d.get? (a + BitVec.ofNat 64 (24 * e + (8 * m + t))) = some (Sym.byteOf (lwk m (xs.getD e 0)) t)) :
    EsAt d a xs := by
  refine ⟨hnw, ProductsInto.bytesAt_of_get? fun q hq => ?_⟩
  rw [LayoutTables.esBytes_length] at hq
  have hq' : 24 * (q / 24) + (8 * (q % 24 / 8) + q % 8) = q := by omega
  have he : q / 24 < xs.length := by omega
  have key := ProductsInto.inBytes_getElem? xs he (show q % 24 / 8 < 3 by omega) (show q % 8 < 8 by omega)
  have hb := h (q / 24) he (q % 24 / 8) (by omega) (q % 8) (by omega)
  rw [hq'] at key hb
  rw [hb, key, ProductsInto.Kernel.lwk_eq (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  rfl

/-- **The iterator past a row of its front.** -/
theorem It.adv {id : List (Nat × Nat)} {m0 : MachineData} {En p fl : Nat} {g g' : Nat → BitVec 64}
    (h : It id m0 En p fl g) (hf : fl ≠ 2) (hlt : (g 35).toNat < (g 36).toNat)
    (h35 : g' 35 = g 35 + BitVec.ofNat 64 1) (he : ∀ j ∈ [36, 37, 38, 39, 40, 41, 42], g' j = g j) :
    It id m0 En (p + 1) fl g' := by
  obtain ⟨ν, ok, pk, hv⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at he
  obtain ⟨e36, e37, e38, e39, e40, e41, e42⟩ := he
  have e35 : (g' 35).toNat = (g 35).toNat + 1 := by
    rw [h35, toNat_add_ofNat _ _ (by have := (g 36).isLt; omega)]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ok.front hf
  refine ⟨ν, ⟨by omega, fun h => absurd h hf, fun _ => ⟨h1, by rw [e35]; omega, by rw [e36]; omega,
    by rw [e36, e37]; exact h4, by rw [e36]; exact h5, fun row h7 h8 => h6 row (by omega) (by rw [e36] at h8; exact h8)⟩,
    fun h => by rw [e37]; rw [e38] at h; exact ok.done h,
    fun h1' h2' => by rw [e37]; rw [e38] at h1'; rw [e37] at h2'; exact ok.runs h1' h2'⟩,
    by rwa [e38, e39, e40], fun hf' => by rw [e41, e42]; exact hv hf'⟩

section
variable [Host] {k S Sm n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- The output is not among the bytes a call to the stage changes. -/
theorem out_not_ch (hI : Inp S identity values r base n m0) (hS : 448 ≤ S) {dst : BitVec 64} {len : Nat}
    (hdl : (rspOf m0).toNat - 440 ≤ dst.toNat ∧ dst.toNat + len ≤ (rspOf m0).toNat) {a : BitVec 64}
    (ha : InRange (reg m0 .rdx) (outN n) a) : ¬Ch S m0 dst len a := by
  have ho := out_apart hI
  have := stack_facts hI
  rw [out_iff hI] at ha
  unfold outN at ho ha
  rintro (h | h | h)
  · unfold FrameW at h; omega
  · rw [inRange_iff (by omega)] at h; omega
  · omega

/-- **The row staged**: `memcpy` of its 96 bytes into the stage, to `c304`. -/
theorem st2_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    (hcpy : MemcpySpec Sm) (hSm : Sm + 448 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH st2 (fun g d => Bs S n m0 g d ∧ QS n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 440 (Out S n m0) NoH c304 (fun g d => Bs S n m0 g d ∧ Q304 n identity values r base m0 g d) g' st' ∧
      g' 33 = g 33 ∧ (g' 45).toNat + 4 = (g 45).toNat) st := by
  obtain ⟨hB, k0, j, hq, f2, hlt, h48, hv⟩ := hA.p
  have hf := hA.fixed
  have h4 := hq.four
  have hj : j ≤ 1 := by have := hq.left; have := hq.sl.sz; omega
  have hsf := stack_facts hI
  have e17 : (g 17).toNat = (rspOf m0).toNat - 440 := by rw [hf.base_eq, rsp_sub hI (by omega)]
  have e46 : (g 46).toNat = (g 17).toNat + 96 + 96 * j := by
    rw [hq.stg, toNat_add_ofNat _ _ (by omega)]; omega
  have e48 : g 48 = BitVec.ofNat 64 4 := BitVec.eq_of_toNat_eq (by rw [h48]; rfl)
  obtain ⟨ν, ok, -, -⟩ := hq.it
  have hcur : (g 35).toNat = base + k0 + j := (ok.front f2).2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wSt2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := st2.envAt k g st.data
  have b0 : env.base 0 = g 17 := base_rs (rs := rs1) rfl (by decide)
  have hrsp : rspOf st1.data = g 17 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 (-8)) aSt2.1]
    show env.base 0 + BitVec.ofInt 64 (-8) = _
    rw [b0, BitVec.sub_eq_add_neg]; rfl
  have hdi : reg st1.data .rdi = g 46 := hm.regs .rdi (.var 46) aSt2.2.1
  have hsi : reg st1.data .rsi = g 17 + BitVec.ofNat 64 296 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 296) aSt2.2.2.1]
    show env.base 0 + BitVec.ofInt 64 296 = _
    rw [b0]; rfl
  have hdx : (reg st1.data .rdx).toNat = 96 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ aSt2.2.2.2]
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 48) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 48) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = 96
    rw [e48]; rfl
  have hkp : ∀ i ∈ [17, 25, 26, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 102, 112, 113],
      gOf σcSt2 env i = g i := gOf_keepAll rfl (by decide)
  refine (mstep (Q' := Q304 n identity values r base m0) hI hS hcpy hSm hA rfl rfl rfl rfl rfl rfl
    hq.b1.2.1 hq.b1.2.2 hm hpc rfl (.inr rfl) cSt2 (by decide) hrsp hdi hsi hdx (.inl ⟨by omega, by omega⟩)
    (fun a ha => .inl ?_)
    ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun d2 hcp hch => ?_).mono
    fun st2 h => ⟨_, h, hkp 33 (by simp), by
      show (BinOp.apply .sub .W64 (g 45) (g 48)).toNat + 4 = _
      rw [sub64, e48, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp only [BitVec.toNat_ofNat]; omega⟩
  · rw [inRange_iff (by omega), e46] at ha
    exact ⟨_, List.mem_singleton_self _, g 17, 448, cut_region0 rfl, by simp only; omega, by simp only; omega⟩
  · -- the row's bytes at the stage's next half
    have hsrc : ∀ e < 4, ∀ m < 3, ∀ t < 8,
        d2.dmem.get? (g 46 + BitVec.ofNat 64 (24 * e + (8 * m + t))) =
          some (Sym.byteOf (lwk m ((rowOut values r identity (base + k0 + j)).getD e 0)) t) := by
      intro e he m hm' t ht
      have hw : (⟨0, 296 + 8 * (3 * e + m), 8, .var (90 + (3 * e + m))⟩ : Write) ∈ st2.words := by
        simp only [st2, List.mem_append]
        exact .inl (.inl (.inr (List.mem_map.mpr ⟨3 * e + m, List.mem_range.mpr (by omega), rfl⟩)))
      have hk := hA.m.known _ hw t ht
      have e296 : (g 17 + BitVec.ofNat 64 296).toNat = (g 17).toNat + 296 := toNat_add_ofNat _ _ (by omega)
      rw [hcp _ (by omega), lowW_keep hI hS rfl hf hB.ret hm hA.wf lSt2 (by
        rw [toNat_add_ofNat _ _ (by omega), e296]; omega)]
      rw [show g 17 + BitVec.ofNat 64 296 + BitVec.ofNat 64 (24 * e + (8 * m + t)) =
          env.base 0 + BitVec.ofNat 64 (296 + 8 * (3 * e + m) + t) by
        rw [b0, addr_add]; congr 2; omega]
      refine hk.trans ?_
      show some (Sym.byteOf (g (90 + (3 * e + m))) t) = _
      rw [← Nat.add_assoc, hv e he m hm', hcur]
    have hch' : ∀ a, ¬Ch S m0 (g 46) 96 a → d2.dmem.get? a = st.data.dmem.get? a := hch
    refine ⟨k0, j + 1, hq.b1.congr fun i hi => hkp i (by simp [b1G] at hi ⊢; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨lt, a, sz, left, next⟩ := hq.sl
      exact ⟨lt, by rw [hkp 43 (by simp)]; exact a, by rw [hkp 44 (by simp)]; exact sz,
        by rw [hkp 33 (by simp), hkp 44 (by simp)]; exact left,
        by rw [hkp 32 (by simp), hkp 43 (by simp), hkp 44 (by simp)]; exact next⟩
    · show (BinOp.apply .sub .W64 (g 45) (g 48)).toNat + _ = (gOf σcSt2 env 44).toNat
      rw [hkp 44 (by simp), sub64, e48, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      have := hq.left; simp only [BitVec.toNat_ofNat]; omega
    · show BinOp.apply .add .W64 (g 46) (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32
        (BinOp.apply .add .W64 (g 48) (BinOp.apply .mul .W64 (g 48) (BitVec.ofNat 64 2)))) (BitVec.ofNat 64 8)) = _
      rw [e48, hkp 17 (by simp), add64, hq.stg]
      rw [show BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 2)))) (BitVec.ofNat 64 8) = BitVec.ofNat 64 96 from rfl,
        addr_add]
      congr 2
    · refine esAt_keep hq.done fun i hi => hch' _ (out_not_ch hI hS (by omega) ?_)
      rw [rowsL_length] at hi
      have hn := hq.sl.lt
      rw [out_iff hI, toNat_add_ofNat _ _ (by have := hI.outOff.1; unfold NoWrap at this; unfold outN at this; omega)]
      unfold outN; omega
    · unfold Staged
      rw [hkp 17 (by simp), rowsL_succ]
      refine esAt_append (esAt_keep hq.staged fun i hi => hch' _ ?_) ?_ ?_
      · rw [rowsL_length] at hi
        rw [addr_add]
        rintro (h | h | h)
        · unfold FrameW at h; rw [toNat_add_ofNat _ _ (by omega)] at h; omega
        · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
        · rw [toNat_add_ofNat _ _ (by omega)] at h; omega
      · rw [rowsL_length, addr_add, show 96 + 24 * (4 * j) = 96 + 96 * j by omega, ← hq.stg]
        refine esAt_of_lwk (by rw [rowOut_length]; unfold NoWrap; omega) fun e he m hm' t ht => ?_
        rw [rowOut_length] at he
        exact hsrc e he m hm' t ht
      · rw [rowsL_length, rowOut_length]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hkp 102 (by simp), show base + k0 + (j + 1) = base + k0 + j + 1 by omega]
      exact hq.it.adv f2 hlt (by show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _; rw [add64])
        fun i hi => hkp i (by simp at hi ⊢; omega)

/-- **After a row's `memcpy`**: the next half's head while the slot has scalars left, else the slot's
copy. -/
theorem c304_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH c304 (fun g d => Bs S n m0 g d ∧ Q304 n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 440 (Out S n m0) NoH h8 (fun g d => Bs S n m0 g d ∧ Q8 n identity values r base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH c328 (fun g d => Bs S n m0 g d ∧ Q328 n identity values r base m0 g d) g' st') ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hb1, hsl, hleft, hstg, hdone, hstaged, hit⟩ := hA.p
  have hf := hA.fixed
  have hj : j ≤ 2 := by have := hsl.sz; omega
  have hv : ∀ i, (c304.envAt k g st.data).vars i = g i := fun _ => rfl
  have b0 := beq_lit (g 45) (show 0 < 2 ^ 64 by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC304 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- scalars left: the next half
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, and64, eq64, b0, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    let env := c304.envAt k g st.data
    have hkp : ∀ i ∈ sG ++ itG ++ [102], gOf σC304h env i = g i := gOf_keepAll rfl (by decide)
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σC304h) (env := env) rfl (edgeOk2_low eC304h) (by decide)
    have f34 : gOf σC304h env 34 = g 102 := rfl
    refine .done _ ⟨_, .inl (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := c304) (B := h8) (σ := σC304h) (p := 12)
      (Q' := Q8 n identity values r base m0) eC304h (by decide) (fresh2_none (by decide)) (fun _ => al0_ok rfl h27)
      (fun q hq => by cases hq) fun hk => ⟨k0, j, ?_⟩), k3_keep (by decide)⟩
    have e : ∀ i ∈ sG, gOf σC304h env i = g i := fun i hi => hkp i (by simp [hi])
    simp only [sG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
    obtain ⟨e17, e25, e26, e32, e33, e43, e44, e45, e46, e112, e113⟩ := e
    obtain ⟨lt, a, sz, left, next⟩ := hsl
    rw [f34]
    have hb1s : ∀ i ∈ b1G, i ∈ sG ++ itG ++ [102] := by decide
    refine ⟨hb1.congr fun i hi => hkp i (hb1s i hi), ⟨lt, by rw [e43]; exact a, by rw [e44]; exact sz,
      by rw [e33, e44]; exact left, by rw [e32, e43, e44]; exact next⟩, by rw [e45, e44]; exact hleft,
      by rw [e45]; omega, by rw [e46, e17]; exact hstg,
      done_keep hI (by omega) (fun a ha => hk a fun h => ha (by unfold FrameW at h; omega)) lt.le hdone,
      by unfold Staged; rw [e17]; exact staged_keep hI (by omega) hf hk hj hstaged,
      hit.congr fun i hi => hkp i (by simp [hi])⟩
  · -- the slot staged whole: its copy
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, and64, eq64, b0, Bool.not_eq_false', decide_eq_true_eq] at c1
    let env := c304.envAt k g st.data
    obtain ⟨-, -, -, h27⟩ := hB.keep (σ := σC304c) (env := env) rfl (edgeOk2_low eC304c) (by decide)
    have hg : gOf σC304c env = g := funext fun i => gOf_keep rfl
    have hjj : j = (g 44).toNat / 4 := by omega
    subst hjj
    refine .done _ ⟨_, .inr (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := c304) (B := c328) (σ := σC304c) (p := 12)
      (Q' := Q328 n identity values r base m0) eC304c (by decide) (fresh2_none (by decide)) (fun _ => al0_ok rfl h27)
      (fun q hq => by cases hq) fun hk => ?_), k3_keep (by decide)⟩
    rw [hg]
    exact ⟨k0, hb1, hsl, done_keep hI (by omega) (fun a ha => hk a fun h => ha (by unfold FrameW at h; omega))
      hsl.lt.le hdone, staged_keep hI (by omega) hf hk hj hstaged, hit⟩

end

end

end ProverAsm.Bus.X64.FoldWindow
