module

public import ProverAsm.Whir.X64.RecDrain.Prod
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: a row's product in `.LBB677_8`

The slot holds a value. From the loop's head (`h8`) to its first lookup (`l18`): the row's product's
coefficients (`h8_step`); to its second (`l28`): `c0, c1` reduced but for `z` (`l18_step`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Whir.X64.FoldRows (getD_of_lt σL2 mask1 mask2 red_but_z vecOk_setWidth nib_lt
  nib_eval shr64 xo xor64 add64 lw0_add lw1_add lw2_add)
open ProverAsm.Field.Lanes (lw0 lw1 lw2 shuf_spill tabV spill)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk w8 := run code (jumpTable code) cuts h8.i h8.S

sym_walk wL18 := run code (jumpTable code) cuts l18.i l18.S

sym_walk wL28 := run code (jumpTable code) cuts l28.i l28.S

/-- The edge from `l28` to `h8`: the next row, the sum plus the row's product. -/
def σNx8 : List (Nat × Sym) :=
  [(47, .bin .add .W64 (.lit 24) (.var 47)), (48, .bin .add .W64 (.var 48) (.lit 1)), (49, sum2S),
    (50, sum0S), (51, sum1S), (52, .bin .add .W64 (.var 52) (.lit 24)),
    (53, .bin .add .W64 (.var 53) (.lit 24))]

/-- The chunks' counters one chunk on (`.LBB677_16`). -/
def σT : List (Nat × Sym) :=
  [(30, .bin .add .W64 (.var 30) (.lit 1)), (31, .bin .add .W64 (.lit 2048) (.var 31)),
    (32, .bin .add .W64 (.lit 18446744073709549568) (.var 32)),
    (33, .bin .add .W64 (.lit 18446744073709502464) (.var 33)), (34, .bin .add .W64 (.lit 49152) (.var 34))]

/-- The edge from `l28` to `oh`: the next chunk, the slot's value plus the chunk's sum. -/
def σCh8 : List (Nat × Sym) :=
  σT ++ [(35, .bin .merge .W8 (.bin .add .W64 (.lit 24) (.var 47)) (.lit 1)), (36, xo sum0S (.var 36)),
    (37, xo sum1S (.var 37)), (38, xo (.var 38) sum2S)]

/-- The edge from `l28` to `ex`: the slot's value plus the chunk's sum, written back. -/
def σEx8 : List (Nat × Sym) :=
  [(70, .var 43), (71, .var 44), (72, .lit 1), (73, xo sum0S (.var 36)), (74, xo sum1S (.var 37)),
    (75, xo (.var 38) sum2S)]

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : Prm) (c : Claim)

/-- **At `.LBB677_8`'s first lookup**: the row's product's coefficients. -/
abbrev P18 : (Nat → BitVec 64) → MachineData → Prop := PIn rt σ0 m0 P c (Sl8 m0 P c) Red3

/-- **At its second**: `c0, c1` reduced but for `z`. -/
abbrev P28 : (Nat → BitVec 64) → MachineData → Prop := PIn rt σ0 m0 P c (Sl8 m0 P c) Z3

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- Row `j` of chunk `t` is a row of `p` and of `eq`. -/
theorem row_lt (hpre : Pre rt S P c σ0 m0) {g : Nat → BitVec 64} {t j : Nat} (hRw : Rw P c g t j) :
    chunkLo t + j < P.p.length ∧ chunkLo t + j < P.eq.length := by
  have hle := (inv_rows hpre.2.2.2.2.2.2.1).1
  have := hRw.1
  unfold rowsOf chunkHi at this
  omega

/-- **The row's limbs** as a walk from a cut with the rows' regions loads them. -/
theorem row_limbs (hpre : Pre rt S P c σ0 m0) {env : Env} (hkr : KeptR σ0 S m0 P c env.mem0)
    {g : Nat → BitVec 64} {t j : Nat} (hRw : Rw P c g t j) (hRB : RowB P g t j)
    (h10 : env.regions[10]? = some (g 52, 24)) (h11 : env.regions[11]? = some (g 53, 24)) :
    let x := P.p.getD (chunkLo t + j) 0
    let y := P.eq.getD (chunkLo t + j) 0
    (env.load 10 0 8 = lw0 x ∧ env.load 10 8 8 = lw1 x ∧ env.load 10 16 8 = lw2 x) ∧
      env.load 11 0 8 = lw0 y ∧ env.load 11 8 8 = lw1 y ∧ env.load 11 16 8 = lw2 y := by
  obtain ⟨hi, hie⟩ := row_lt hpre hRw
  obtain ⟨hesp, hese⟩ := es_rows hpre hkr
  rw [hRB.1] at h10
  rw [hRB.2] at h11
  simp only [getD_of_lt hi, getD_of_lt hie]
  exact ⟨⟨row_limb hesp hi h10 0, row_limb hesp hi h10 1, row_limb hesp hi h10 2⟩,
    row_limb hese hie h11 0, row_limb hese hie h11 1, row_limb hese hie h11 2⟩

/-- **The row's product**: its coefficients. -/
theorem h8_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH h8 (P8 rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH l18 (P18 rt σ0 m0 P c) g' st' (rtRel σ0.own) ∧ g' 30 = g 30 ∧ g' 48 = g 48) st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, t, j, hLp, hRw, hRB, hSl, hAcc, -⟩ := hA.p
  have hc : Std0 h8 = true := by decide +kernel
  have hkr := keptR hpre hS hA hc hb (by decide +kernel)
  set E0 := h8.envAt k g st.data with hE0
  obtain ⟨⟨p0, p1, p2⟩, e0, e1, e2⟩ := row_limbs (env := E0) hpre hkr hRw hRB rfl rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w8 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have g60 : ∀ i < 60, gOf σ18 E0 i = g i := fun i hi => gOf_lt (by decide) hi
  obtain ⟨hLp', hRw', hRB', hAcc', hb'⟩ := front_keep g60 hLp hRw hRB hAcc hb
  exact .done _ ⟨_, hA.next (B := l18) hm hpc (σ := σ18) (p := 10) (lim := []) (by decide +kernel)
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      fun h => h.elim)
    ⟨⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) (by decide +kernel)
        (by decide) hrt, hlive⟩, hb'⟩, t, j, hLp', hRw', hRB', sl8_keep (fun i hi => g60 i (by omega)) hSl, hAcc',
      n8_c0 p0 p1 p2 e0 e1 e2, n8_c1 p0 p1 p2 e0 e1 e2, n_c2 p0 p1 p2 e0 e1 e2⟩, rfl, rfl⟩

/-- **The first lookup**: `c0, c1` reduced but for `z`. -/
theorem l18_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH l18 (P18 rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH l28 (P28 rt σ0 m0 P c) g' st' (rtRel σ0.own) ∧ g' 30 = g 30 ∧ g' 48 = g 48) st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, t, j, hLp, hRw, hRB, hSl, hAcc, h0, h1, h2⟩ := hA.p
  have hc : Std0 l18 = true := by decide +kernel
  set E0 := l18.envAt k g st.data with hE0
  have hv6 : VecOk E0 mask1 ((st.data.zmms.get512 .mm6).setWidth 128) :=
    vecOk_setWidth (hA.m.vregs .mm6 mask1 rfl)
  have hsh : ∀ j : Nat, j < 2 → ∀ x : BitVec 64, (vlaneAt mask1 j).eval E0 = x >>> 60 →
      (shufLaneSym tabV mask1 j).eval E0 = spill (x >>> 60) := fun j hj x hx =>
    shuf_spill hv6 hj ((hv6 j (by omega)).trans hx) (nib_lt x)
  have hs0 := hsh 0 (by decide) (g 62) (shr64 _ (by decide))
  have hs1 := hsh 1 (by decide) (g 63) (shr64 _ (by decide))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL18 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have g60 : ∀ i < 60, gOf σL2 E0 i = g i := fun i hi => gOf_lt (by decide) hi
  obtain ⟨hLp', hRw', hRB', hAcc', hb'⟩ := front_keep g60 hLp hRw hRB hAcc hb
  exact .done _ ⟨_, hA.next (B := l28) hm hpc (σ := σL2) (p := 10) (lim := []) (by decide +kernel)
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      fun h => h.elim)
    ⟨⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) (by decide +kernel)
        (by decide) hrt, hlive⟩, hb'⟩, t, j, hLp', hRw', hRB', sl8_keep (fun i hi => g60 i (by omega)) hSl, hAcc',
      (red_but_z (lo := .var 64) (hi := .var 62) hs0).trans h0,
      (red_but_z (lo := .var 65) (hi := .var 63) hs1).trans h1, h2⟩, rfl, rfl⟩


/-- **A row's product added**: the next row, or the next chunk with the slot's value plus the chunk's
sum, or that sum written back after the claim's last chunk. -/
theorem l28_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH l28 (P28 rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 112 (Out σ0 S m0) noH h8 (P8 rt σ0 m0 P c) g' st' (rtRel σ0.own) ∧ g' 30 = g 30 ∧
        (-(g' 48)).toNat + 1 = (-(g 48)).toNat) ∨
      (∃ g', At2 k m0 112 (Out σ0 S m0) noH oh (POh rt σ0 m0 P c) g' st' (rtRel σ0.own) ∧ (g' 30).toNat = (g 30).toNat + 1) ∨
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH ex (PX rt σ0 m0 P c) g' st' (rtRel σ0.own)) st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, t, j, hLp, hRw, hRB, hSl, hAcc, h0, h1, h2⟩ := hA.p
  have hLp0 := hLp
  obtain ⟨hst, htl, h30, h31, h32, h33, h34, h39, h40, h41, h42, h43, h44⟩ := hLp0
  obtain ⟨hj, h45, h46, h47, h48⟩ := hRw
  obtain ⟨h52, h53⟩ := hRB
  obtain ⟨x0, hx0, c35, c36, c37, c38⟩ := hSl
  obtain ⟨a49, a50, a51⟩ := hAcc
  have hc : Std0 l28 = true := by decide +kernel
  have h17 := base17 hA
  have h5 : g 5 = P.data := (hA.fixed.regs .rdi).trans hpre.1
  have h18 := base18 hA hc
  have h3 : (g 3).toNat = c.stop := by
    rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact hpre.2.2.1
  have ht := chunk_lt hpre htl
  have hn := n_lt hpre
  obtain ⟨L, hL, hL0, hL1⟩ := rows_pos (n := P.p.length) ht
  set E0 := l28.envAt k g st.data with hE0
  have hv6 : VecOk E0 mask2 ((st.data.zmms.get512 .mm6).setWidth 128) :=
    vecOk_setWidth (hA.m.vregs .mm6 mask2 rfl)
  have hsh : (shufLaneSym tabV mask2 0).eval E0 = spill (g 61 >>> 60) :=
    shuf_spill hv6 (by decide) ((hv6 0 (by decide)).trans nib_eval) (nib_lt _)
  have s0 : sum0S.eval E0 = lw0 (dotPart P.p P.eq t (j + 1)) := by
    rw [dotPart_succ]; exact sum_limb0 h0 a50
  have s1 : sum1S.eval E0 = lw1 (dotPart P.p P.eq t (j + 1)) := by
    rw [dotPart_succ]; exact sum_limb1 h1 a51
  have s2 : sum2S.eval E0 = lw2 (dotPart P.p P.eq t (j + 1)) := by
    rw [dotPart_succ]; exact sum_limb2 hsh h2 a49
  have hR1 : 1 ≤ rowsOf P.p.length t - j := by omega
  have hdone : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 48) (.lit 1)) (.lit 0))).eval E0 =
      !decide (rowsOf P.p.length t - j - 1 = 0) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 48) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
    rw [h48, add_neg_one hR1, negR_eq_zero (by unfold rowsOf chunkHi at *; omega)]
  have hnext : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 30) (.lit 1)) (.var 3)).eval E0 =
      decide (t + 1 = c.stop) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1)) (g 3) = _
    rw [h30]; exact next_eq (by omega) h3
  -- the chunk's sum, at its last row
  have hdc : rowsOf P.p.length t - j - 1 = 0 → dotPart P.p P.eq t (j + 1) = dotChunk P.p P.eq t :=
    fun h => by rw [dotChunk_eq, show j + 1 = rowsOf P.p.length t by omega]
  have hcm : ∀ {σ : List (Nat × Sym)} {st' : MachineState} {Sy : SState},
      Match E0 Sy st'.data → writesWithin Sy [] = true → Bases P c (gOf σ E0) →
      Cm rt σ0 m0 P c (gOf σ E0) st'.data := fun hm hw hb' =>
    ⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) hw (by decide) hrt, hlive⟩, hb'⟩
  have hbase : ∀ {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}, Std0 B = true →
      g' 17 = g 17 → g' 5 = g 5 → g' 18 = g 18 → Bases P c g' → ∀ {i : Nat} {b : BitVec 64} {n : Nat},
      i < 10 → (regs0 m0 P c)[i]? = some (b, n) → (B.envAt k g' d).base i = b :=
    fun {B g' d} hB e17 e5 e18 hb' {i b n} hi h => Env.base_eq (n := n)
      (show (B.regions g')[i]? = _ by rw [regions_eq hB (e17.trans h17) (e5.trans h5) (e18.trans h18) hb' hi, h])
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL28 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the next row
    have hR : ¬rowsOf P.p.length t - j - 1 = 0 := by
      have := hdone.symm.trans hcd.1; simpa using this
    have gl : ∀ i < 47, gOf σNx8 E0 i = g i := fun i hi => gOf_lt (by decide) hi
    obtain ⟨hLp', hb'⟩ := lp_keep (fun i hi => gl i (by omega)) hLp hb
    have e47 : gOf σNx8 E0 47 = BitVec.ofNat 64 (49152 * c.start + 16 + 24 * (j + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 47) = _; rw [h47]; exact off_next
    have hRw' : Rw P c (gOf σNx8 E0) t (j + 1) := by
      refine ⟨by omega, (gl 45 (by decide)).trans h45, (gl 46 (by decide)).trans h46, e47, ?_⟩
      show BinOp.apply .add .W64 (g 48) (BitVec.ofNat 64 1) = _
      rw [h48, add_neg_one hR1, show rowsOf P.p.length t - j - 1 = rowsOf P.p.length t - (j + 1) by omega]
    have hRB' : RowB P (gOf σNx8 E0) t (j + 1) :=
      ⟨by show BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 24) = _; rw [h52]; exact base_next P.pp,
        by show BinOp.apply .add .W64 (g 53) (BitVec.ofNat 64 24) = _; rw [h53]; exact base_next P.ep⟩
    have hi : chunkLo t + (j + 1) < P.p.length := by unfold rowsOf chunkHi at *; omega
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine .done _ (.inl ⟨_, hA.next (B := h8) hm hpc (σ := σNx8) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_rows hpre hS hk (by decide +kernel) rfl rfl rfl ((gl 17 (by decide)).trans h17)
        ((gl 5 (by decide)).trans h5) ((gl 18 (by decide)).trans h18) hb' hi
        (by show some (gOf σNx8 E0 52, 24) = _; rw [hRB'.1])
        (by show some (gOf σNx8 E0 53, 24) = _; rw [hRB'.2]))
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        fun h => h.elim)
      ⟨hcm hm (by decide +kernel) hb', t, j + 1, hLp', hRw', hRB',
        sl8_keep (fun i hi => gl i (by omega)) ⟨x0, hx0, c35, c36, c37, c38⟩, ⟨s2, s0, s1⟩, trivial⟩, rfl, ?_⟩)
    · simp only [h8, alRow, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (gOf σNx8 E0 46) (gOf σNx8 E0 47) = _
        rw [Env.base_eq (n := 24) (show (h8.envAt k (gOf σNx8 E0) st'.data).regions[10]? =
          some (gOf σNx8 E0 52, 24) from rfl), add64, gl 46 (by decide), h46, e47, hRB'.1]
        exact alias_row P.pp hst
      · show BinOp.apply .add .W64 (gOf σNx8 E0 45) (gOf σNx8 E0 47) = _
        rw [Env.base_eq (n := 24) (show (h8.envAt k (gOf σNx8 E0) st'.data).regions[11]? =
          some (gOf σNx8 E0 53, 24) from rfl), add64, gl 45 (by decide), h45, e47, hRB'.2]
        exact alias_row P.ep hst
    · rw [hRw'.2.2.2.2, h48, negToNat (by unfold rowsOf at *; omega), negToNat (by unfold rowsOf at *; omega)]
      omega
  · -- the claim's last chunk: the slot written back
    have hlast : t + 1 = c.stop := of_decide_eq_true (hnext.symm.trans hcd.1)
    have hR : rowsOf P.p.length t - j - 1 = 0 := by
      have := hdone.symm.trans hcd.2.1; simpa using this
    have gO : ∀ i, (σEx8.lookup i).isNone → gOf σEx8 E0 i = g i := fun i hi => by
      show ((σEx8.lookup i).getD (.var i)).eval E0 = _
      rw [Option.isNone_iff_eq_none.mp hi]; rfl
    have hb' : Bases P c (gOf σEx8 E0) := by
      obtain ⟨b20, b21, b22, b23, b24, b25, b26⟩ := hb
      exact ⟨(gO 20 rfl).trans b20, (gO 21 rfl).trans b21, (gO 22 rfl).trans b22,
        (gO 23 rfl).trans b23, (gO 24 rfl).trans b24, (gO 25 rfl).trans b25, (gO 26 rfl).trans b26⟩
    have hsum : slotSum P.p P.eq (old m0 P c) c.start c.stop = some (x0 + dotChunk P.p P.eq t) := by
      rw [← hlast, slotSum_succ _ _ _ hst, hx0]; rfl
    refine .done _ (.inr (.inr ⟨_, hA.next (B := ex) hm hpc (σ := σEx8) (p := 10) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        fun h => h.elim)
      ⟨hcm hm (by decide +kernel) hb', _, hsum, rfl, ?_, ?_, ?_⟩⟩))
    · simp only [ex, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 44) (g 43) = _ + BitVec.ofInt 64 0
      rw [hbase (by decide +kernel) (gO 17 rfl) (gO 5 rfl) (gO 18 rfl) hb' (i := 9) (by decide) rfl, add64,
        h44, h43, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_comm]
      rfl
    · show BinOp.apply .xor .W64 (sum0S.eval E0) (g 36) = _
      rw [xor64, s0, c36, hdc hR, lw0_add, BitVec.xor_comm]
    · show BinOp.apply .xor .W64 (sum1S.eval E0) (g 37) = _
      rw [xor64, s1, c37, hdc hR, lw1_add, BitVec.xor_comm]
    · show BinOp.apply .xor .W64 (g 38) (sum2S.eval E0) = _
      rw [xor64, s2, c38, hdc hR, lw2_add]
  · -- the next chunk
    have hlast : ¬t + 1 = c.stop := of_decide_eq_false (hnext.symm.trans hcd.1)
    have hR : rowsOf P.p.length t - j - 1 = 0 := by
      have := hdone.symm.trans hcd.2.1; simpa using this
    have gO : ∀ i, (σCh8.lookup i).isNone → gOf σCh8 E0 i = g i := fun i hi => by
      show ((σCh8.lookup i).getD (.var i)).eval E0 = _
      rw [Option.isNone_iff_eq_none.mp hi]; rfl
    have hb' : Bases P c (gOf σCh8 E0) := by
      obtain ⟨b20, b21, b22, b23, b24, b25, b26⟩ := hb
      exact ⟨(gO 20 rfl).trans b20, (gO 21 rfl).trans b21, (gO 22 rfl).trans b22,
        (gO 23 rfl).trans b23, (gO 24 rfl).trans b24, (gO 25 rfl).trans b25, (gO 26 rfl).trans b26⟩
    obtain ⟨n30, n31, n32, n33, n34⟩ := chunk_next (s := c.start) hst
    refine .done _ (.inr (.inl ⟨_, hA.next (B := oh) hm hpc (σ := σCh8) (p := 10) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        fun h => h.elim)
      ⟨hcm hm (by decide +kernel) hb', t + 1, ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_,
        (gO 39 rfl).trans h39, (gO 40 rfl).trans h40, (gO 41 rfl).trans h41, (gO 42 rfl).trans h42,
        (gO 43 rfl).trans h43, (gO 44 rfl).trans h44⟩, ?_⟩, ?_⟩))
    · simp only [oh, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σCh8 E0 39 = _ + BitVec.ofInt 64 (-8)
        rw [gO 39 rfl, h39, hbase (by decide +kernel) (gO 17 rfl) (gO 5 rfl) (gO 18 rfl) hb' (i := 7)
          (by decide) rfl]; bv_omega
      · show gOf σCh8 E0 42 = _ + BitVec.ofInt 64 (-8)
        rw [gO 42 rfl, h42, hbase (by decide +kernel) (gO 17 rfl) (gO 5 rfl) (gO 18 rfl) hb' (i := 6)
          (by decide) rfl]; bv_omega
    · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _; rw [h30]; exact n30
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 2048) (g 31) = _; rw [h31]; exact n31
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709549568) (g 32) = _; rw [h32]; exact n32
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709502464) (g 33) = _; rw [h33]; exact n33
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 49152) (g 34) = _; rw [h34]; exact n34
    · rw [slotSum_succ _ _ _ hst, hx0]
      refine ⟨tag_merge _, ?_, ?_, ?_⟩
      · show BinOp.apply .xor .W64 (sum0S.eval E0) (g 36) = _
        rw [xor64, s0, c36, hdc hR, lw0_add, BitVec.xor_comm]
      · show BinOp.apply .xor .W64 (sum1S.eval E0) (g 37) = _
        rw [xor64, s1, c37, hdc hR, lw1_add, BitVec.xor_comm]
      · show BinOp.apply .xor .W64 (g 38) (sum2S.eval E0) = _
        rw [xor64, s2, c38, hdc hR, lw2_add]
    · show (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1)).toNat = (g 30).toNat + 1
      rw [h30, n30, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]

end

end

end ProverAsm.Whir.X64.RecDrain
