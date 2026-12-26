module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fold

/-!
# `stack_offsets`: the fold's body

`gq_step`: the step `j` of the model's fold (`foldAt_succ`): the running total stored at the index's
offset (`UsizesAt.set`), then the total grown by `1 << size`; the head again, or after the `n`th
step the fold's end. The total stays below `2^64` (`foldAt_snd_le` and the contract's bound).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wGq := run code (jumpTable code) cuts gq.i gq.S

/-- The running total grown by `1 << size`, the size's low byte. -/
def totS : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 10 0 1))) (.var 34)

/-- RDX one word further. -/
def rdx8 : Sym := .bin .add .W64 (.lit 8) (.var 33)

/-- The edge from `gq` to `f`: one step further. -/
def σGF : List (Nat × Sym) := [(33, rdx8), (34, totS), (28, .bin .add .W64 (.var 26) rdx8)]

/-- The edge from `gq` to `e`: the total. -/
def σGE : List (Nat × Sym) := [(34, totS)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The fold's body**: one step of the model's fold; the head again, or the fold's end. -/
theorem gq_step (hp : Placed code k) (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) gq (PG rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 sizes) g' st' (rtRel σ0.own) ∧
        (g 33).toNat < (g' 33).toNat) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) e (PE rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h27, j, hj, h33, h36, h35, h28, σ1, hrt, hlive, hnb26, hnb32, h26z, h26a, h32z,
    h32a, hord, hoffs, h34⟩ := hA.p
  obtain ⟨-, -, hsz0, -, hlt64, hsum, -, -⟩ := pre_parts hpre
  have hn8 := len8 hpre
  have hjo : j < (offsetsOrder sizes).length := by rw [order_length]; exact hj
  have hidx : (offsetsOrder sizes)[j] < sizes.length := order_lt sizes (List.getElem_mem hjo)
  have hs : sizes[(offsetsOrder sizes)[j]] < 64 := hlt64 _ (List.getElem_mem hidx)
  have hgetD : sizes.getD (offsetsOrder sizes)[j] 0 = sizes[(offsetsOrder sizes)[j]] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  have h36' : g 36 = BitVec.ofNat 64 (offsetsOrder sizes)[j] :=
    BitVec.eq_of_toNat_eq (by rw [h36, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have e35 : g 35 = reg m0 .rsi + BitVec.ofNat 64 (8 * (offsetsOrder sizes)[j]) := by
    rw [h35, h36', mul8_ofNat (by omega)]
  have e28 : g 28 = g 32 + BitVec.ofNat 64 (8 * (offsetsOrder sizes)[j]) := by
    rw [h28, h36', mul8_ofNat (by omega)]
  have hb10 : (gq.envAt k g st.data).regions[10]? = some (g 35, 8) := rfl
  have hb11 : (gq.envAt k g st.data).regions[11]? = some (g 28, 8) := rfl
  -- the size, read
  have hszst : UsizesAt st.data.dmem (reg m0 .rsi) sizes :=
    UsizesAt.of_eq hsz0 fun i hi => mine_kept hpre hS hA (by decide +kernel) (sizes_mine hpre hi)
  have hldb : (gq.envAt k g st.data).load 10 0 1 =
      BitVec.ofNat 64 sizes[(offsetsOrder sizes)[j]] := by
    refine load_byte hb10 ?_ (by omega)
    show UsizeAt st.data.dmem _ _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, e35]
    exact hszst.2 _ hidx
  -- the running total
  have hT1 : (foldAt sizes (j + 1)).2 = (foldAt sizes j).2 + 2 ^ sizes[(offsetsOrder sizes)[j]] := by
    rw [foldAt_succ sizes hj]; dsimp only [offsetsStep]; rw [hgetD]
  have hTle := foldAt_snd_le sizes (j + 1)
  have hTv : totS.eval (gq.envAt k g st.data) = BitVec.ofNat 64 (foldAt sizes (j + 1)).2 := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply (.zext .W8) .W32 ((gq.envAt k g st.data).load 10 0 1))) (g 34) = _
    rw [hldb, shl_size hs, add64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h34, hT1]
    omega
  -- the two blocks apart
  have hap : Apart (g 32) (8 * sizes.length) (g 26) (8 * sizes.length) := by
    have := hrt.2.1.1.2.1
    unfold LiveDisjoint at this
    rw [hlive] at this
    exact (List.pairwise_cons.mp this).1 _ List.mem_cons_self
  have hnw32 := hnb32.2.1
  have hnw26 := hnb26.2.1
  unfold NoWrap at hnw32 hnw26
  have h28n : (g 28).toNat = (g 32).toNat + 8 * (offsetsOrder sizes)[j] := by
    rw [e28, toNat_add_ofNat _ _ (by omega)]
  -- the memory a leaf of the body leaves
  have hleaf : ∀ {st' : MachineState} {Sy : SState}, Match (gq.envAt k g st.data) Sy st'.data →
      writesWithin Sy [(11, 0, 8)] = true →
      (∀ u < 8, findWrite 11 (0 + u) Sy.mem = some (.var 34, u)) →
      RtAt rt σ0 m0 σ1 st'.data ∧ Kept st.data.dmem st'.data.dmem ∧
        UsizesAt st'.data.dmem (g 26) (offsetsOrder sizes) ∧
        UsizesAt st'.data.dmem (g 32) (foldAt sizes (j + 1)).1 := fun {st'} {Sy} hm hw hwr => by
    have hso := hm.sameOutside_within hA.wf hw
    have hslot : ∀ a, InLim (gq.envAt k g st.data) [(11, 0, 8)] a →
        (g 28).toNat ≤ a.toNat ∧ a.toNat < (g 28).toNat + 8 := fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb11, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simpa using h1, h2⟩
    have hkeep : ∀ a, ¬((g 28).toNat ≤ a.toNat ∧ a.toNat < (g 28).toNat + 8) →
        st'.data.dmem.get? a = st.data.dmem.get? a := fun a h => hso a fun ha => h (hslot a ha)
    refine ⟨hrt.frame hso (hm.kept_ro hA.wf) (fun a ha ho => ?_) (fun l hl i hi ha => ?_),
      hm.kept_ro hA.wf, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hslot a ha
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 32) (a := a) (n := 8 * sizes.length)
        (by omega) (by omega)
      exact (hnb32.2.2 i hi).2 ho
    · obtain ⟨h1, h2⟩ := hslot _ ha
      obtain ⟨t, ht, he⟩ := addr_of_range (b := g 32) (a := gotAddr l + BitVec.ofNat 64 i)
        (n := 8 * sizes.length) (by omega) (by omega)
      refine hrt.got.2.1 _ (by rw [hlive]; exact List.mem_cons_self ..) l hl i hi ?_
      rw [he]
      exact ProverAsm.Commit.X64.inRange_add _ ht
    · refine UsizesAt.of_eq hord fun i hi => hkeep _ fun h => ?_
      rw [order_length] at hi
      rw [toNat_add_ofNat _ _ (by omega)] at h
      unfold Apart at hap
      omega
    · rw [foldAt_succ sizes hj]
      refine UsizesAt.set hoffs ?_ fun t ht hout => hkeep _ fun h => ?_
      · have := Coarsen.usize_leaf (off := 0) (v := .var 34) hm hb11 (by omega) hwr
        rw [show (Sym.var 34).eval (gq.envAt k g st.data) = g 34 from rfl, h34, e28,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
        exact this
      · rw [foldAt_length] at ht
        rw [toNat_add_ofNat _ _ (by omega)] at h
        omega
  have hold : ∀ i < 8, Hp σ0 m0 g (g 28 + BitVec.ofNat 64 i) := fun i hi => by
    rw [e28, addr_add]; exact (hnb32.2.2 _ (by omega)).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wGq ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the head again
    obtain ⟨hrt', hk, hord', hoffs'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have hne : g 27 ≠ BitVec.ofNat 64 8 + g 33 := by
      simpa [SBool.eval, Sym.eval, eqW, add64, rdx8] using hc.1
    have e33 : (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 33)).toNat = 8 * (j + 1) := by
      rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat, h33]; omega
    have hlt : j + 1 < sizes.length := by
      rcases Nat.lt_or_eq_of_le (show j + 1 ≤ sizes.length by omega) with h | h
      · exact h
      · exfalso; apply hne; apply BitVec.eq_of_toNat_eq
        rw [h27, ← add64, e33, h]
    have e28' : BinOp.apply .add .W64 (g 26) (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 33)) =
        g 26 + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [add64 (g 26)]; congr 1; exact BitVec.eq_of_toNat_eq (by rw [e33, BitVec.toNat_ofNat]; omega)
    have hslot : NewBlk σ0 m0 σ1 st'.data (gOf σGF (gq.envAt k g st.data) 28) 8 := by
      show NewBlk σ0 m0 σ1 st'.data (BinOp.apply .add .W64 (g 26)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 33))) 8
      rw [e28']
      exact (hnb26.kept hk).sub (o := 8 * (j + 1)) (n' := 8) (by omega) (by decide)
    refine .done _ (.inl ⟨_, hA.nextF (k0 := 18) (B := f) hm hpc (σ := σGF) (p := 10)
      (lim := [(11, 0, 8)]) (by decide +kernel)
      (fresh_slot hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl
        (fun r hr => by interval_cases r <;> rfl) rfl (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σGF) (ex := []) (B := f) (r := 11)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb11
        (Hb := Hp σ0 m0 (gOf σGF (gq.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, j + 1, hlt, e33, by rw [← add64]; rfl,
        σ1, hrt', hlive, hnb26.kept hk, hnb32.kept hk, h26z, h26a, h32z, h32a, hord', hoffs',
        by rw [show gOf σGF (gq.envAt k g st.data) 34 = totS.eval (gq.envAt k g st.data) from rfl,
          hTv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩,
      by show (g 33).toNat < (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 33)).toNat
         rw [e33, h33]; omega⟩)
    simp only [f, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (env := f.envAt k (gOf σGF (gq.envAt k g st.data)) st'.data)
      (b := gOf σGF (gq.envAt k g st.data) 28) (n := 8) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · -- the fold's end
    obtain ⟨hrt', hk, hord', hoffs'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
    have heq : g 27 = BitVec.ofNat 64 8 + g 33 := by
      simpa [SBool.eval, Sym.eval, eqW, add64, rdx8] using hc.1
    have hjn : j + 1 = sizes.length := by
      have := congrArg BitVec.toNat heq
      rw [h27, BitVec.toNat_add, BitVec.toNat_ofNat, h33] at this
      omega
    refine .done _ (.inr ⟨_, hA.nextF (k0 := 18) (B := e) hm hpc (σ := σGE) (p := 10)
      (lim := [(11, 0, 8)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σGE) (ex := []) (B := e) (r := 11)
        (fun _ _ => rfl) (by decide +kernel) (by decide +kernel) hb11
        (Hb := Hp σ0 m0 (gOf σGE (gq.envAt k g st.data))) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, h27, by omega, σ1, hrt', hlive, hnb26.kept hk,
        hnb32.kept hk, h26z, h26a, h32z, h32a, hord', by rw [← hjn]; exact hoffs',
        by rw [show gOf σGE (gq.envAt k g st.data) 34 = totS.eval (gq.envAt k g st.data) from rfl,
          hTv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hjn]⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
