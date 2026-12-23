module

public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Facts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: the kernel's two calls

After `memcpy` (`mc`) the walk copies groups 0 to 3 of the block to the operands at local 448,
640, 832 and 1024 and calls the kernel (`VerticalProductsSpec`) with the result at 64
(`mc_step`); after it (`k1`), groups 4 to 7, the result at 256 (`k1_step`). `kcall` is the call
common to both, `copy_x8` and `keep_x8` the walks' copies and the bytes they keep.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wMc := run code (jumpTable code) cuts mc.i mc.S
sym_walk wK1 := run code (jumpTable code) cuts k1.i k1.S

/-- The walk from `mc` copies local `1984 ..< 2752` (groups 0 to 3) to the operands at 448. -/
theorem wMc_cp : (List.range 768).all (fun q => decide
    (findWrite 3 (448 + q) wMc.S0.mem = some (.load 3 (1984 + 8 * (q / 8)) 8, q % 8))) = true := by
  heavy_decide

/-- The walk from `mc` keeps groups 4 to 7. -/
theorem wMc_keep (j : Nat) (hj : j < 4) :
    (List.range 192).all (fun q => decide (findWrite 3 (2752 + 192 * j + q) wMc.S0.mem = none)) = true := by
  interval_cases j <;> heavy_decide

/-- The walk from `k1` copies local `2752 ..< 3520` (groups 4 to 7) to the operands at 448. -/
theorem wK1_cp : (List.range 768).all (fun q => decide
    (findWrite 3 (448 + q) wK1.S0.mem = some (.load 3 (2752 + 8 * (q / 8)) 8, q % 8))) = true := by
  heavy_decide

/-- The walk from `k1` keeps the first products, at 64. -/
theorem wK1_keep :
    (List.range 192).all (fun q => decide (findWrite 3 (64 + q) wK1.S0.mem = none)) = true := by
  heavy_decide

section
variable [Host] {k S Sk : Nat} {cur : List E} {m0 : MachineData}

/-- A walk's copy of four `F192x8`s in the local area from `src` to the operands at 448. -/
theorem copy_x8 {c : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (h3 : (c.envAt k g st.data).regions[3]? = some (g 20, 3584))
    (hm : Match (c.envAt k g st.data) Sy st1.data) {src : Nat}
    (hw : (List.range 768).all (fun q => decide
      (findWrite 3 (448 + q) Sy.mem = some (.load 3 (src + 8 * (q / 8)) 8, q % 8))) = true)
    {v : Nat → Fin 8 → E}
    (hx : ∀ κ < 4, X8At st.data.dmem (g 20 + BitVec.ofNat 64 (src + 192 * κ)) (v κ))
    {κ : Nat} (hκ : κ < 4) : X8At st1.data.dmem (g 20 + BitVec.ofNat 64 (448 + 192 * κ)) (v κ) := by
  refine bytesAt_of_get? fun q hq => ?_
  rw [x8Bytes_length] at hq
  have hw' := of_decide_eq_true (List.all_eq_true.mp hw (192 * κ + q) (List.mem_range.mpr (by omega)))
  rw [addr_add, show 448 + 192 * κ + q = 448 + (192 * κ + q) by omega,
    hm.mem 3 (g 20) 3584 h3 _ (by omega)]
  unfold memByte
  rw [hw']
  show some (byteOf ((c.envAt k g st.data).load 3 _ 8) _) = _
  rw [byteOf_load (by omega) le_rfl, Env.base_eq h3,
    show src + 8 * ((192 * κ + q) / 8) + (192 * κ + q) % 8 = src + 192 * κ + q by omega,
    ← addr_add, show (c.envAt k g st.data).mem0 = st.data.dmem from rfl,
    hx κ hκ q (by rw [x8Bytes_length]; exact hq), Option.getD_some, List.getElem?_eq_getElem]

/-- An `F192x8` in the local area that a walk does not write. -/
theorem keep_x8 {c : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (h3 : (c.envAt k g st.data).regions[3]? = some (g 20, 3584))
    (hm : Match (c.envAt k g st.data) Sy st1.data) {o : Nat} (ho : o + 192 ≤ 3584)
    (hw : (List.range 192).all (fun q => decide (findWrite 3 (o + q) Sy.mem = none)) = true)
    {v : Fin 8 → E} (hx : X8At st.data.dmem (g 20 + BitVec.ofNat 64 o) v) :
    X8At st1.data.dmem (g 20 + BitVec.ofNat 64 o) v := by
  refine bytesAt_of_get? fun q hq => ?_
  rw [x8Bytes_length] at hq
  have hw' := of_decide_eq_true (List.all_eq_true.mp hw q (List.mem_range.mpr hq))
  rw [addr_add, hm.mem 3 (g 20) 3584 h3 _ (by omega)]
  unfold memByte
  rw [hw']
  show st.data.dmem.get? _ = _
  rw [← addr_add, hx q (by rw [x8Bytes_length]; exact hq), List.getElem?_eq_getElem]

omit [Host] in
/-- An `F192x8` that a callee does not write. -/
theorem X8At.keep {d d' : DataMem} {a : BitVec 64} {v : Fin 8 → E} (hx : X8At d a v)
    (h : ∀ q < 192, d'.get? (a + BitVec.ofNat 64 q) = d.get? (a + BitVec.ofNat 64 q)) :
    X8At d' a v := fun q hq => by
  rw [x8Bytes_length] at hq
  rw [h q hq]; exact hx q (by rw [x8Bytes_length]; exact hq)

/-- The GOT slot's base ghost, at a cut that places it. -/
theorem g18_of {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {fsz : Nat} (hA : At2 k m0 fsz Out' H c P g st) (hc : c.rs.take 5 = baseRs)
    (hlab : c.S.labels.lookup (gotLabel "memcpy") = some 1) : g 18 = gotAddr "memcpy" := by
  obtain ⟨-, h1, -, -, -⟩ := regions_base (k := k) hc g st.data
  rw [← Env.base_eq h1]
  exact hA.m.labels _ _ hlab

/-- A callee's scratch stack, entered from the local area, misses the regions of a cut from `f`
on. -/
theorem below_apart (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {c : Cut2} (hc : c.rs = baseRs)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (hl : LocOk m0 (g 20))
    (h21 : g 21 = g 20 - BitVec.ofNat 64 8) (h18 : g 18 = gotAddr "memcpy") (h19 : g 19 = tblAddr)
    {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat} (hr : (c.envAt k g d).regions[r]? = some (b, n))
    {i : Nat} (hi : i < n) {a : BitVec 64} (ha : a = b + BitVec.ofNat 64 i) :
    ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (g 20).toNat - 8) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := regions_base (k := k) (c := c) (by rw [hc]; rfl) g d
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hf.base_eq
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have hr5 : r < 5 := by
    have := regions_lt (B := c.toCut) (g' := g) hr
    rw [hc] at this; simpa [baseRs] using this
  subst ha
  intro hs
  interval_cases r
  · rw [h0] at hr; cases hr
    rw [h17, toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hs; omega
  · rw [h1] at hr; cases hr
    obtain ⟨hgn, hga, -, -⟩ := got_facts hpre
    rw [h18] at hs
    unfold NoWrap at hgn; unfold Apart at hga; rw [rsp_sub_toNat hpre le_rfl] at hga
    rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
  · rw [h2] at hr; cases hr
    obtain ⟨htn, hta, -, -⟩ := tbl_parts hpre
    rw [h19] at hs
    unfold NoWrap at htn; unfold Apart at hta; rw [rsp_sub_toNat hpre le_rfl] at hta
    rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
  · rw [h3] at hr; cases hr
    rw [toNat_add_ofNat _ _ (by omega)] at hs; omega
  · rw [h4] at hr; cases hr
    rw [h21, toNat_add_ofNat _ _ (by rw [l8]; omega), l8] at hs; omega

/-- **A call of the kernel** from a cut from `f` on to `B`: operands at local 448, 640, 832 and
1024, the result at `ro`. -/
theorem kcall (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) (hk : VerticalProductsSpec Sk)
    (hSk : Sk + 3704 ≤ S) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState} {i : Nat}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) A P g st) (hB : Base S cur m0 g st.data)
    (hc : A.rs = baseRs) (hlab : A.S.labels.lookup (gotLabel "memcpy") = some 1)
    (hlab2 : A.S.labels.lookup ".LCPI308_0" = some 2)
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call kernelLabel i)) (hi : B.i = i)
    {ro : Nat} (hro : ro + 192 ≤ 448) (hro32 : ro % 32 = 0)
    (hrdi : reg st1.data .rdi = g 20 + BitVec.ofNat 64 ro)
    (hrsi : reg st1.data .rsi = g 20 + BitVec.ofNat 64 448)
    (hrdx : reg st1.data .rdx = g 20 + BitVec.ofNat 64 640)
    (hrcx : reg st1.data .rcx = g 20 + BitVec.ofNat 64 832)
    (hr8 : reg st1.data .r8 = g 20 + BitVec.ofNat 64 1024)
    (hrsp : rspOf st1.data = g 20 - BitVec.ofNat 64 8) {a b c d : Fin 8 → E}
    (hops : X8At st1.data.dmem (g 20 + BitVec.ofNat 64 448) a ∧
      X8At st1.data.dmem (g 20 + BitVec.ofNat 64 640) b ∧
      X8At st1.data.dmem (g 20 + BitVec.ofNat 64 832) c ∧
      X8At st1.data.dmem (g 20 + BitVec.ofNat 64 1024) d)
    (hlim : writesWithin Sy dirtyB = true) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A B 5 Sy dirtyB [(3, ro, ro + 192)] [] = true)
    (hcov : (A.dirty ++ dirtyB ++ [(3, ro, ro + 192)]).all (covered σ (exOf [] []) A B) = true)
    (hBrs : B.rs.take 5 = baseRs) (hBb : B.bounds = alignB)
    (hg19 : ∀ d2, gC σ [] [] (A.envAt k g st.data) d2 19 = g 19)
    (hg20 : ∀ d2, gC σ [] [] (A.envAt k g st.data) d2 20 = g 20)
    (hg22 : ∀ d2, gC σ [] [] (A.envAt k g st.data) d2 22 = g 22)
    (hP' : ∀ d2 : MachineData, Base S cur m0 g d2 →
      SameOutside st.data.dmem d2.dmem (fun q => scratch m0 S q) →
      (∀ q, ¬InRange (g 20 + BitVec.ofNat 64 ro) 192 q → (g 20).toNat - 8 ≤ q.toNat →
        d2.dmem.get? q = st1.data.dmem.get? q) →
      X8At d2.dmem (g 20 + BitVec.ofNat 64 ro) (prodX8 a b c d) → Kept m0.dmem d2.dmem →
      Fresh2 m0 d2 (Out S m0) B (gC σ [] [] (A.envAt k g st.data) d2) 5 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ [] [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) B P' g' st2 ∧ g' 22 = g 22) st1 := by
  obtain ⟨-, -, -, h3, -⟩ := regions_base (k := k) (c := A) (by rw [hc]; rfl) g st.data
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  obtain ⟨hl1, -, hl3⟩ := id hB.loc
  have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have h18 := g18_of hA (by rw [hc]; rfl) hlab
  have h19 := g19_of hA (by rw [hc]; rfl) hlab2
  have htal := (tbl_parts hpre).2.2.2
  have hM1 : Mem S cur m0 st1.data := mem_dirty hpre hS (by rw [hc]; rfl) hA hB hm hlim
  have hs1 := same_dirty hpre hS (by rw [hc]; rfl) hA hB hm hlim
  have eo : ∀ o, o ≤ 3584 → (g 20 + BitVec.ofNat 64 o).toNat = (g 20).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨ktn, kta, -, ktal⟩ := ktbl_parts hpre
  unfold NoWrap at ktn
  unfold Apart at kta
  rw [rsp_sub_toNat hpre le_rfl] at kta
  have hoff : ∀ o, ro ≤ o → o ≤ 1024 → (g 20 + BitVec.ofNat 64 o).toNat % 32 = ro % 32 →
      (g 20 + BitVec.ofNat 64 o).toNat % 32 = 0 ∧ OffStack st1.data Sk (g 20 + BitVec.ofNat 64 o) 192 :=
    fun o h1 h2 h3 => by
      have e : (rspOf st1.data - BitVec.ofNat 64 Sk).toNat = (g 20).toNat - 8 - Sk := by
        rw [hrsp, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [l8]; omega), l8]
      refine ⟨by omega, ?_, ?_⟩
      · unfold NoWrap; rw [eo o (by omega)]; omega
      · unfold Apart; rw [eo o (by omega), e]; omega
  have hPc : KPre Sk a b c d st1.data := by
    refine ⟨(hm.df).trans hB.df, stackOk_below hpre hk0 (n := Sk) (by rw [hrsp, l8]; omega)
      (by rw [hrsp, l8]; omega), by rw [hrsp, l8]; omega,
      ktbl_at hpre hM1 hk0 (by rw [hrsp, l8]; omega) (by rw [hrsp, l8]; omega),
      hrsi ▸ hops.1, hrdx ▸ hops.2.1, hrcx ▸ hops.2.2.1, hr8 ▸ hops.2.2.2,
      by rw [hrdi]; intro q hq; rw [addr_add]; exact hk1 _ (hA.wf.mapped 3 (g 20) 3584 h3 _ (by omega)),
      fun r hr => ?_, fun r hr => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hrdi]; exact hoff ro le_rfl (by omega) (by rw [eo ro (by omega)]; omega)
      · rw [hrsi]; exact hoff 448 (by omega) (by omega) (by rw [eo 448 (by omega)]; omega)
      · rw [hrdx]; exact hoff 640 (by omega) (by omega) (by rw [eo 640 (by omega)]; omega)
      · rw [hrcx]; exact hoff 832 (by omega) (by omega) (by rw [eo 832 (by omega)]; omega)
      · rw [hr8]; exact hoff 1024 (by omega) (by omega) (by rw [eo 1024 (by omega)]; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hrdi]
      unfold Apart
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hrsi, eo ro (by omega), eo 448 (by omega)]; omega
      · rw [hrdx, eo ro (by omega), eo 640 (by omega)]; omega
      · rw [hrcx, eo ro (by omega), eo 832 (by omega)]; omega
      · rw [hr8, eo ro (by omega), eo 1024 (by omega)]; omega
    · rw [hrdi]; change Apart _ 192 ktblAddr 32; unfold Apart; rw [eo ro (by omega)]; omega
  refine Eventually.mono (At2.call hA hm hpc (hk a b c d) hPc hi (B := B) (H' := Hout cur m0)
    (P' := P') (σ := σ) (res := []) (resM := []) (p := 5) (lim := dirtyB)
    (clim := [(3, ro, ro + 192)]) (cp := []) (Rc := scratch st1.data Sk) hok
    fun st2 hq => ?_) fun st2 h => ⟨_, h, hg22 _⟩
  obtain ⟨hdf2, hx, hso, hsaved⟩ := hq
  have hdst : ∀ {q : BitVec 64}, InRange (reg st1.data .rdi) 192 q →
      (g 20).toNat + ro ≤ q.toNat ∧ q.toNat < (g 20).toNat + ro + 192 := fun h => by
    rw [hrdi, inRange_iff (by rw [eo ro (by omega)]; omega), eo ro (by omega)] at h; omega
  have hsc : ∀ {q : BitVec 64}, scratch st1.data Sk q →
      (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (g 20).toNat - 8 :=
    fun h => below_loc hpre hS hSk hB.loc hrsp h
  have hscr0 : ∀ q, InRange (reg st1.data .rdi) 192 q ∨ scratch st1.data Sk q → scratch m0 S q :=
    fun q h => (scratch_iff hpre).mpr (by
      rcases h with h | h
      · have := hdst h; omega
      · have := hsc h; omega)
  have hs2 : SameOutside st.data.dmem st2.data.dmem (scratch m0 S) := fun q hq => by
    rw [hso q (fun h => hq (hscr0 q h)), hs1 q hq]
  have hBase : Base S cur m0 g st2.data := ⟨fun q hq => by
    rw [hso q (fun h => hq (.inl (hscr0 q h)))]
    exact hM1 q hq, hdf2, hB.loc, hB.ret⟩
  obtain ⟨hfr, hal, hPP⟩ := hP' st2.data hBase hs2 (fun q h1 h2 => by
      refine hso q fun h => h.elim (fun h => h1 ?_) fun h => ?_
      · rw [← hrdi]; exact h
      · have := hsc h; omega) (by rw [← hrdi]; exact hx) (hk0.trans hsaved.2)
  have hin : ∀ q, InRange (reg st1.data .rdi) 192 q →
      InLim (A.envAt k g st.data) [(3, ro, ro + 192)] q := fun q h =>
    ⟨(3, ro, ro + 192), List.mem_singleton_self _, g 20, 3584, h3, (hdst h).1,
      show q.toNat < (g 20).toNat + (ro + 192) by have := (hdst h).2; omega⟩
  refine ⟨⟨fun q hq => hso q fun h => h.elim (fun h => hq (.inl (hin q h))) fun h => hq (.inr (.inl h)),
    fun q h => .inl ((Out_iff hpre (by omega)).mpr (by have := hsc h; omega)),
    fun r b n hr j hj h => below_apart hpre hS hc hA.fixed hB.loc hB.ret h18 h19 hr hj rfl (hsc h),
    hsaved.2, hsaved.1⟩, (fun c hc => by cases hc), hfr, hal, ?_, ?_, hPP⟩
  · rw [hBb]
    exact alignB_ok (c := B) (g := gC σ [] [] (A.envAt k g st.data) st2.data) hBrs
      (by rw [hg20]; exact hB.loc) (by rw [hg19]; exact h19) htal _
  · intro q h
    rcases h with h | h
    · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcov h)
    · exact .inr (.inl h)

/-- **After `memcpy`**: groups 0 to 3 to the operands, the kernel's first call, to `k1`. -/
theorem mc_step (hp : Placed code k) (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S)
    (hk : VerticalProductsSpec Sk) (hSk : Sk + 3704 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) mc (Pmc S cur m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) k1 (Pk1 S cur m0) g' st' ∧ g' 22 = g 22)
      st := by
  have hP := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨-, -, -, h3, h4⟩ := regions_base (k := k) (c := mc) rfl g st.data
  have hreg : ∀ (r : Reg64) (o : Nat), wMc.S0.reg r = some (.ptr 3 (o : Int)) →
      reg st1.data r = g 20 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (mc.envAt k g st.data).base 3 + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq h3, BitVec.ofInt_natCast]
  have hrsp : rspOf st1.data = g 20 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 3 (-8)) rfl,
      alias_ret (k := k) (c := mc) (g := g) rfl hP.ret st.data, Env.base_eq h4, hP.ret,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hops : ∀ κ < 4, X8At st1.data.dmem (g 20 + BitVec.ofNat 64 (448 + 192 * κ))
      (grp cur (g 22).toNat κ) := fun κ hκ =>
    copy_x8 h3 hm wMc_cp (v := grp cur (g 22).toNat)
      (fun κ hκ => hP.tr κ (by omega)) hκ
  have hgC : ∀ d2, gC [] [] [] (mc.envAt k g st.data) d2 = g := fun _ => funext fun _ => rfl
  refine kcall hpre hS hk hSk hA hP.toBase rfl rfl rfl hm hpc rfl (ro := 64) (by decide) (by decide)
    (hreg .rdi 64 rfl) (hreg .rsi 448 rfl) (hreg .rdx 640 rfl) (hreg .rcx 832 rfl)
    (hreg .r8 1024 rfl) hrsp ⟨hops 0 (by decide), hops 1 (by decide), hops 2 (by decide),
      hops 3 (by decide)⟩ (by decide +kernel) (σ := []) (by decide +kernel) (by decide +kernel) rfl rfl
    (fun d2 => by rw [hgC]) (fun d2 => by rw [hgC]) (fun d2 => by rw [hgC]) fun d2 hB2 hs2 hkeep hx _ => ?_
  rw [hgC d2]
  refine ⟨fresh2_none (by decide), fun q hq => ?_, ⟨hB2, hP.blk, hP.nbw, hP.r14,
      hP.rows.frame hs2 (fun a h ho => out_not_scratch0 hpre ho h) hpre, fun j hj => ?_, hx⟩⟩
  · simp only [k1, List.mem_singleton] at hq
    subst hq
    exact alias_ret (k := k) (c := k1) (g := g) rfl hP.ret d2
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  have hx0 := hP.tr (4 + j) (by omega)
  rw [show 1984 + 192 * (4 + j) = 2752 + 192 * j by omega] at hx0
  have hx := keep_x8 h3 hm (by omega) (wMc_keep j hj) hx0
  refine hx.keep fun q hq => hkeep _ (fun h => ?_) ?_
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **After the kernel's first call**: groups 4 to 7 to the operands, the kernel's second call, to
`k2`. -/
theorem k1_step (hp : Placed code k) (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S)
    (hk : VerticalProductsSpec Sk) (hSk : Sk + 3704 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) k1 (Pk1 S cur m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) k2 (Pk2 S cur m0) g' st' ∧ g' 22 = g 22)
      st := by
  have hP := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨-, -, -, h3, h4⟩ := regions_base (k := k) (c := k1) rfl g st.data
  have hreg : ∀ (r : Reg64) (o : Nat), wK1.S0.reg r = some (.ptr 3 (o : Int)) →
      reg st1.data r = g 20 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (k1.envAt k g st.data).base 3 + BitVec.ofInt 64 (o : Int) = _
    rw [Env.base_eq h3, BitVec.ofInt_natCast]
  have hrsp : rspOf st1.data = g 20 - BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 3 (-8)) rfl,
      alias_ret (k := k) (c := k1) (g := g) rfl hP.ret st.data, Env.base_eq h4, hP.ret,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hops : ∀ κ < 4, X8At st1.data.dmem (g 20 + BitVec.ofNat 64 (448 + 192 * κ))
      (grp cur (g 22).toNat (4 + κ)) := fun κ hκ =>
    copy_x8 h3 hm wK1_cp (v := fun κ => grp cur (g 22).toNat (4 + κ)) hP.hi hκ
  have hp0 := keep_x8 h3 hm (o := 64) (by omega) wK1_keep hP.p0
  have hblk := hP.blk
  have h3r : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hout : outAt.eval (k1.envAt k g st.data) = reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat) := by
    show BinOp.apply .add .W64 (g 3) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 22)
      (BinOp.apply .mul .W64 (g 22) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7)) = _
    rw [bmul, badd, bshl _ (by decide), badd, shl7_m3 _ (blk_bound hpre hblk), h3r]
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h18 := g18_of hA rfl rfl
  have h19 := g19_of hA rfl rfl
  obtain ⟨hmp, hnw, hap, -, hnot⟩ := output_part hpre (by omega) (o := 384 * (g 22).toNat) (n := 384)
    (by decide) (by omega)
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub_toNat hpre le_rfl] at hap
  refine kcall hpre hS hk hSk hA hP.toBase rfl rfl rfl hm hpc rfl (ro := 256) (by decide) (by decide)
    (hreg .rdi 256 rfl) (hreg .rsi 448 rfl) (hreg .rdx 640 rfl) (hreg .rcx 832 rfl)
    (hreg .r8 1024 rfl) hrsp ⟨hops 0 (by decide), hops 1 (by decide), hops 2 (by decide),
      hops 3 (by decide)⟩ (by decide +kernel) (σ := [(26, outAt)]) (by decide +kernel)
    (by decide +kernel) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun d2 hB2 hs2 hkeep hx hk02 => ?_
  have hb5 : (k2.regions (gC [(26, outAt)] [] [] (k1.envAt k g st.data) d2))[5]? =
      some (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat), 384) := by
    rw [← hout]; rfl
  refine ⟨fun r hr b n hb => ?_, fun q hq => ?_,
    ⟨⟨hB2.mem, hB2.df, hB2.loc, hB2.ret⟩, hP.blk, hP.nbw, hP.r14,
      hP.rows.frame hs2 (fun a h ho => out_not_scratch0 hpre ho h) hpre, hp0.keep fun q hq => ?_,
      hx⟩⟩
  · -- the block's outputs, new at the edge
    have hr5 : r = 5 := by
      have := regions_lt (B := k2.toCut) hb
      simp [k2, baseRs] at this; omega
    subst hr5
    rw [hb5] at hb
    cases hb
    refine ⟨fun i hi => hk02 _ (hmp i hi), by unfold NoWrap; omega,
      fun r2 b2 n2 hne hb2 _ => ?_, fun _ i hi => hnot i hi, fun h => absurd h (by decide)⟩
    have hr6 : r2 < 5 := by
      have := regions_lt (B := k2.toCut) hb2
      simp [k2, baseRs] at this; omega
    have hj := hP.blk
    have hnwo := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
    unfold NoWrap at hnwo
    have he := toNat_add_ofNat (reg m0 .rdx) (384 * (g 22).toNat) (by omega)
    have hreg2 : ∀ j, j < 5 → (k2.regions (gC [(26, outAt)] [] [] (k1.envAt k g st.data) d2))[j]? =
        (baseRs.map fun p => (g p.1, p.2))[j]? := fun j hj => by
      interval_cases j <;> rfl
    rw [hreg2 r2 hr6] at hb2
    unfold Apart
    interval_cases r2
    · cases hb2
      show (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat + 384 ≤ (g 17).toNat ∨ (g 17).toNat + 56 ≤ (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat
      rw [h17, h48]; omega
    · cases hb2
      obtain ⟨hgn, -, -, hga⟩ := got_facts hpre
      unfold NoWrap at hgn; unfold Apart at hga
      show (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat + 384 ≤ (g 18).toNat ∨ (g 18).toNat + 8 ≤ (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat
      rw [h18]; omega
    · cases hb2
      have hta := tbl_apart_out hpre (by omega)
      obtain ⟨htn, -, -, -⟩ := tbl_parts hpre
      unfold NoWrap at htn; unfold Apart at hta
      show (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat + 384 ≤ (g 19).toNat ∨ (g 19).toNat + 32 ≤ (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat
      rw [h19]; omega
    · cases hb2
      show (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat + 384 ≤ (g 20).toNat ∨ (g 20).toNat + 3584 ≤ (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat
      omega
    · cases hb2
      show (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat + 384 ≤ (g 21).toNat ∨ (g 21).toNat + 8 ≤ (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat
      rw [hP.ret, l8]; omega
  · -- the aliases
    simp only [k2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_ret (k := k) (c := k2) rfl hB2.ret d2
    · have e1 : outAt.eval (k2.envAt k (gC [(26, outAt)] [] [] (k1.envAt k g st.data) d2) d2) =
          outAt.eval (k1.envAt k g st.data) := rfl
      show _ = (k2.envAt k _ d2).base 5 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (k2.envAt k _ d2).regions[5]? = _ from hb5), e1, hout,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- the first products, kept
    have h1 : ¬InRange (g 20 + BitVec.ofNat 64 256) 192 (g 20 + BitVec.ofNat 64 64 + BitVec.ofNat 64 q) := by
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), addr_add,
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    refine hkeep _ h1 ?_
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]
    omega

end

end

end ProverAsm.Bus.X64.ProductsInto
