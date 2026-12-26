module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Inv

/-!
# `from_iter<F192>`: the loop's regions and the block

The pair and the output's slot, new at each edge to the loop's head (`fresh_hd`), at the addresses the code
computes (`loop_aliases`); the block across a leaf that writes the frame, the result or the next slot
(`blkInv_core`, `BlkInv.snoc`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off)
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutTables (esBytes_length)

set_option Elab.async false

@[expose] public section

theorem lw0_add (x y : E) : lw0 (x + y) = lw0 x ^^^ lw0 y := k_add _ _
theorem lw1_add (x y : E) : lw1 (x + y) = lw1 x ^^^ lw1 y := k_add _ _
theorem lw2_add (x y : E) : lw2 (x + y) = lw2 x ^^^ lw2 y := k_add _ _

/-- A region's range of bytes. -/
theorem inLim_one {env : Env} {j : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[j]? = some (b, n))
    {a : BitVec 64} (h : InLim env [(j, 0, n)] a) : ∃ t < n, a = b + BitVec.ofNat 64 t := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact addr_of_range (by simpa using h1) (by simpa using h2)

/-- The loop's regions. -/
theorem loop_region {c : Cut2} (hrs : c.rs = loopRs) {g' : Nat → BitVec 64} {j : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.regions g')[j]? = some (b, n)) :
    (j < 5 ∧ (rs0.map fun p => (g' p.1, p.2))[j]? = some (b, n)) ∨ (j = 5 ∧ b = g' 40 ∧ n = 48) ∨
      (j = 6 ∧ b = g' 41 ∧ n = 24) := by
  rw [Cut.regions_get, hrs] at h
  rcases Nat.lt_or_ge j 5 with hj | hj
  · refine .inl ⟨hj, ?_⟩
    rw [← h, List.getElem?_map]
    show _ = Option.map _ ((rs0 ++ [(40, 48), (41, 24)])[j]?)
    rw [List.getElem?_append_left (by simp [rs0]; omega)]
  · match j, hj with
    | 5, _ => simp [loopRs, rs0] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    | 6, _ => simp [loopRs, rs0] at h; exact .inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)
    | j + 7, _ => simp [loopRs, rs0] at h

/-- **The loop's aliases**: the pair at `ptr + 2 · 24 i`, the slot at `p + 24 i`. -/
theorem loop_aliases [Host] {c : Cut2} (hc : c.aliases = loopAl) (hrs : c.rs = loopRs) {k : Nat}
    {g' : Nat → BitVec 64} {d : MachineData}
    (h40 : g' 40 = BinOp.apply .add .W64 (g' 20) (BinOp.apply .mul .W64 (g' 27) (BitVec.ofNat 64 2)))
    (h41 : g' 41 = BinOp.apply .add .W64 (g' 25) (g' 27)) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g' d) = (c.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  rw [hc]
  intro q hq
  simp only [loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb5 : (c.envAt k g' d).base 5 = g' 40 := Env.base_eq (b := g' 40) (n := 48) (by
    show (c.regions g')[5]? = _; rw [Cut.regions_get, hrs]; rfl)
  have hb6 : (c.envAt k g' d).base 6 = g' 41 := Env.base_eq (b := g' 41) (n := 24) (by
    show (c.regions g')[6]? = _; rw [Cut.regions_get, hrs]; rfl)
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g' 20) (BinOp.apply .mul .W64 (g' 27) (BitVec.ofNat 64 2)) = _
    rw [hb5, h40, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · show BinOp.apply .add .W64 (g' 25) (g' 27) = _
    rw [hb6, h41, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData}

/-- **The pair and the slot at the edge to the loop's head.** -/
theorem fresh_hd (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {g' : Nat → BitVec 64} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h5 : g' 5 = reg m0 .rdi) (h4 : g' 4 = reg m0 .rsi) (h18 : g' 18 = gotAddr "malloc") (h19 : g' 19 = tabAddr)
    {i : Nat} (hi : i < nOf v) {p : BitVec 64} {σ : RtState} (hnb : NewBlk σ0 m0 σ d p (24 * nOf v))
    (h40 : g' 40 = ptr + BitVec.ofNat 64 (48 * i)) (h41 : g' 41 = p + BitVec.ofNat 64 (24 * i)) :
    Fresh2 m0 d (Ou σ0 S m0) hd g' 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hv, -, ⟨-, hpw⟩⟩ := pre_parts hpre
  have hnwv := hv.1
  have hnwb := hnb.2.1
  unfold NoWrap at hnwv hnwb
  have hL : 48 * i + 48 ≤ 24 * v.length := by unfold nOf at hi; omega
  have hN : 24 * i + 24 ≤ 24 * nOf v := by omega
  have hrdi : Apart (reg m0 .rdi) 24 ptr (24 * v.length) := (List.pairwise_cons.mp hpw).1 (ptr, _) (by simp)
  have hpair : ∀ j < 48, Mine σ0 S m0 (ptr + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact v_mine hpre (by omega)
  have hslot : ∀ j < 24, Blk σ0 m0 (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hnb.2.2 _ (by omega)).1
  have hpt : (ptr + BitVec.ofNat 64 (48 * i)).toNat = ptr.toNat + 48 * i := toNat_add_ofNat _ _ (by omega)
  have hst : (p + BitVec.ofNat 64 (24 * i)).toNat = p.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  -- the regions every cut has
  have hrs0 : ∀ j2 b2 n2, j2 < 5 → (rs0.map fun p => (g' p.1, p.2))[j2]? = some (b2, n2) →
      0 < n2 ∧ ((j2 = 0 ∧ ∀ t < n2, Frm m0 (b2 + BitVec.ofNat 64 t)) ∨
        (0 < j2 ∧ ∀ t < n2, Mine σ0 S m0 (b2 + BitVec.ofNat 64 t))) := fun j2 b2 n2 hj2 h =>
    ⟨region_pos (by decide) h, rs0_kind hpre hS h17 h5 h4 h18 h19 hj2 h⟩
  intro j hj b n hb
  rcases loop_region (c := hd) rfl hb with ⟨hj5, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · omega
  · -- the pair
    rw [h40]
    refine ⟨fun t ht => hk.getRt (hpair t ht).2.1 (hpair t ht).1, by unfold NoWrap; rw [hpt]; omega,
      fun j2 b2 n2 hne hb2 hro => ?_, fun _ t ht => (hpair t ht).not_out hpre, fun h => by simp [hd] at h⟩
    rcases loop_region (c := hd) rfl hb2 with ⟨hj2, h2⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨hn2, hf | ⟨hj0, -⟩⟩ := hrs0 j2 b2 n2 hj2 h2
      · exact apart_symm (apart_frm_mine hpre hS hn2 (by decide) hf.2 hpair)
      · have hj1 : j2 = 1 := by
          rcases hro with h | h
          · exact absurd (by simp [hd] : 5 ∈ hd.ro) h
          · simp [hd] at h; omega
        subst hj1
        simp only [rs0, List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [h5]
        unfold Apart at hrdi ⊢
        rw [hpt]
        omega
    · exact absurd rfl hne
    · rw [h41]; exact apart_mine_blk (by decide) (by decide) hpair hslot
  · -- the slot
    rw [h41]
    refine ⟨fun t ht => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hnb.1 _ (by omega),
      by unfold NoWrap; rw [hst]; omega, fun j2 b2 n2 hne hb2 _ => ?_, fun h => by simp [hd] at h,
      fun _ t ht => ?_⟩
    · rcases loop_region (c := hd) rfl hb2 with ⟨hj2, h2⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
      · obtain ⟨hn2, hf | ⟨-, hm⟩⟩ := hrs0 j2 b2 n2 hj2 h2
        · exact apart_symm (apart_frm_blk hpre hS hn2 (by decide) hf.2 hslot)
        · exact apart_symm (apart_mine_blk hn2 (by decide) hm hslot)
      · rw [h40]; exact apart_symm (apart_mine_blk (by decide) (by decide) hpair hslot)
      · exact absurd rfl hne
    · rcases hslot t ht with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- A byte of a frame range is a frame byte. -/
theorem inLim_frm (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 56)) = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) : Frm m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hqs⟩ := hl q hq
  rw [hq0, region0 hA hc] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact (frame_byte hpre hS (lo := q.2.1) (hi := q.2.2) hqs h1 h2).1

/-- **The runtime across a leaf** that writes the frame only. -/
theorem rtAt_frame (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 56)) = true)
    {σ : RtState} (hrt : RtAt rt σ0 m0 σ st.data) : RtAt rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun _ ha => (frm_safe hpre hS hrt (inLim_frm hpre hS hA hc hl ha)).1)
    (fun l hl' t ht ha => (frm_safe hpre hS hrt (inLim_frm hpre hS hA hc hl ha)).2 l hl' t ht rfl)

/-- **A byte of a block** the runtime handed out may be written. -/
theorem blk_safe {σ : RtState} {d : MachineData} {p : BitVec 64} {N : Nat} (hrt : RtAt rt σ0 m0 σ d)
    (hl : (p, N) ∈ σ.live) (hnb : NewBlk σ0 m0 σ d p N) {j : Nat} (hj : j < N) :
    Safe σ (p + BitVec.ofNat 64 j) := by
  refine ⟨(hnb.2.2 j hj).2, fun l hl' t ht he => hrt.got.2.1 _ hl l hl' t ht ?_⟩
  rw [← he, inRange_nat hnb.2.1, toNat_off hnb.2.1 hj]
  omega

/-- **The block across a leaf** that writes the frame, the result or the block past its first `i` outputs. -/
theorem blkInv_core (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {p : BitVec 64} {i : Nat}
    {d d' : MachineData} (h : BlkInv rt σ0 m0 v r p i d) (hi : i ≤ nOf v) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ a, R a → Frm m0 a ∨ InRange (reg m0 .rdi) 24 a ∨
      ∃ j, 24 * i ≤ j ∧ j < 24 * nOf v ∧ a = p + BitVec.ofNat 64 j) :
    BlkInv rt σ0 m0 v r p i d' := by
  obtain ⟨σ, hrt, hlive, hnb, h0, h8, hes⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  have hnwR : NoWrap (reg m0 .rdi) 24 := (hall _ (List.mem_cons_self ..)).1.1
  have hmem : (p, 24 * nOf v) ∈ σ.live := by rw [hlive]; exact List.mem_cons_self ..
  have hsafe : ∀ a, R a → Safe σ a := fun a ha => by
    rcases hR a ha with hf | hr | ⟨j, -, hj, rfl⟩
    · exact frm_safe hpre hS hrt hf
    · obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' hnwR hr
      exact res_safe hpre hrt hj
    · exact blk_safe hrt hmem hnb hj
  have hlen : ((outOf v r).take i).length = i := by
    rw [List.length_take, outOf_length]; unfold nOf at hi; omega
  have hnwb := hnb.2.1
  unfold NoWrap at hnwb
  refine ⟨σ, hrt.frame hs hk (fun a ha => (hsafe a ha).1) (fun l hl t ht ha => (hsafe _ ha).2 l hl t ht rfl),
    hlive, hnb.kept hk, h0, h8, hes.1, fun j hj => ?_⟩
  have hj' : j < 24 * i := by rw [esBytes_length, hlen] at hj; exact hj
  have hblk : Blk σ0 m0 (p + BitVec.ofNat 64 j) := (hnb.2.2 j (by omega)).1
  rw [hs _ fun ha => ?_]
  · exact hes.2 j hj
  · rcases hR _ ha with hf | hr | ⟨j', hj1, hj2, he⟩
    · exact hblk.not_frm hpre hS hf
    · obtain ⟨t, ht, he⟩ := ProverX64V3Clmul.Shim.Callees.inRange_exists' hnwR hr
      exact (res_mine hpre ht).not_blk (he ▸ hblk)
    · have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega

/-- **One more output in the block**: its bytes at slot `i`, the rest kept. -/
theorem BlkInv.snoc (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {p : BitVec 64} {i : Nat}
    {d d' : MachineData} (h : BlkInv rt σ0 m0 v r p i d) (hi : i < nOf v) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ a, R a → Frm m0 a ∨ InRange (reg m0 .rdi) 24 a ∨
      ∃ j, 24 * i ≤ j ∧ j < 24 * nOf v ∧ a = p + BitVec.ofNat 64 j)
    {x : E} (hx : EsAt d'.dmem (p + BitVec.ofNat 64 (24 * i)) [x]) (hout : (outOf v r)[i]? = some x) :
    BlkInv rt σ0 m0 v r p (i + 1) d' := by
  obtain ⟨σ, hrt, hlive, hnb, h0, h8, hes⟩ := blkInv_core hpre hS h hi.le hs hk hR
  have hlen : ((outOf v r).take i).length = i := by
    rw [List.length_take, outOf_length]; unfold nOf at hi; omega
  have htake : (outOf v r).take (i + 1) = (outOf v r).take i ++ [x] := by
    rw [List.take_add_one, hout]; rfl
  refine ⟨σ, hrt, hlive, hnb, h0, h8, ?_⟩
  rw [htake]
  have hnwb := hnb.2.1
  unfold NoWrap at hnwb
  exact esAt_snoc hes (by rw [hlen]; exact hx) (by unfold NoWrap; rw [hlen]; omega)

omit [Host] in
/-- The output stored at slot `i`, as `w01`, `w01`, `w2` of the coefficients. -/
theorem out_limbs [Kraken.Labels] {env : Env} {lo y : E} (h50 : env.vars 50 = lw0 lo) (h51 : env.vars 51 = lw1 lo)
    (h52 : env.vars 52 = lw2 lo) (c0 : red (env.vars 60) (env.vars 61) = lw0 y)
    (c1 : red (env.vars 62) (env.vars 63) = lw1 y) (c2 : red (env.vars 64) (env.vars 65) = lw2 y) :
    (w01 (.var 50) (.var 60) (.var 61) (shufLaneSym tabV mask01 0)).eval env = lw0 (lo + y) ∧
      (w01 (.var 51) (.var 62) (.var 63) (shufLaneSym tabV mask01 1)).eval env = lw1 (lo + y) ∧
      (w2 (.var 52) (.var 64) (.var 65) (shufLaneSym tabV mask2 0)).eval env = lw2 (lo + y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [w01_eval (lo := .var 50) (l := .var 60) (h := .var 61) mask01_0, lw0_add]
    show env.vars 50 ^^^ red (env.vars 60) (env.vars 61) = _
    rw [h50, c0]
  · rw [w01_eval (lo := .var 51) (l := .var 62) (h := .var 63) mask01_1, lw1_add]
    show env.vars 51 ^^^ red (env.vars 62) (env.vars 63) = _
    rw [h51, c1]
  · rw [w2_eval (lo := .var 52) (l := .var 64) (h := .var 65) mask2_0, lw2_add]
    show env.vars 52 ^^^ red (env.vars 64) (env.vars 65) = _
    rw [h52, c2]

/-- The table aligned: the bound of `rc`. -/
theorem tab_bound (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {env : Env}
    (hb : env.regions[4]? = some (tabAddr, 16)) : ((alignFact 4 16).1.eval env).toNat < (alignFact 4 16).2 := by
  obtain ⟨-, -, ⟨-, -, hal, -⟩, -⟩ := pre_parts hpre
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [Env.base_eq hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
