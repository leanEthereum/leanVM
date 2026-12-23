module

public import ProverAsm.Bus.X64.Sort.SmallP.Exits

/-!
# `small_sort_general<(usize, Placement)>`: the left half's insertion

`la_step`, `lb_step`, `lz_step`: from the head of step `i` (`la`), the inner loop (`lb`) and the hole at `0` (`lz`):
`tmp = v[i]` stays when it is not below the scratch's `[i - 1]`, else the hole moves left until the element before it
is not above `tmp`, which then fills it (`Model.Sort.holeAt`). After the last element, the right half's head or, when
it is presorted, the merge.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Facts every insertion leaf shares -/

theorem getD_take {L : List T} {n j : Nat} (h : j < n) : (L.take n).getD j default = L.getD j default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h, ← List.getD_eq_getElem?_getD]

/-- A key the code reads, as a number. -/
theorem kb_eq (L : List T) (j : Nat) : kb tripleKey L j = BitVec.ofNat 64 (L.getD j default).2.2 := rfl

theorem toNat_small {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- An insertion's presorted part past its source's end: all of it, sorted. -/
theorem ins_over {src L : List T} {i : Nat} (hI : Ins src L i) (hi : src.length ≤ i) :
    L.Perm src ∧ L.Pairwise Le ∧ L.take i = L := by
  obtain ⟨hl, -, hp, hs⟩ := hI
  rw [List.take_of_length_le (by omega)] at hp hs ⊢
  rw [List.take_of_length_le hi] at hp
  exact ⟨hp, hs, rfl⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **An insertion leaf**: its writes the frame and the range `[lo, hi)` of region 2 (the scratch's element `t` on):
the runtime and the slice kept, the bytes it may change, its range outer memory. -/
theorem ins_leaf (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data)
    {t n lo hi : Nat} (hr2 : (A.envAt k g st.data).regions[2]? = some (el (sp m0) t, n)) (hhi : 24 * t + hi ≤ 1152)
    (hw : writesWithin Sy (frD ++ [(2, lo, hi)]) = true) (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem)
    (hv : EAt st.data (reg m0 .rdi) xs) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (frD ++ [(2, lo, hi)])) ∧
      ∀ a, InLim (A.envAt k g st.data) [(2, lo, hi)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  have h0 := env0 hA hA0 (d := st.data)
  have hst : ∀ a, InLim (A.envAt k g st.data) (frD ++ [(2, lo, hi)]) a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
    refine inLim_stack fun q hq => ?_
    simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨_, _, h0, ?_, ?_⟩ <;> rw [rsp_sub (by omega)] <;> (try dsimp only) <;> omega
    · refine ⟨_, _, hr2, ?_, ?_⟩ <;> rw [el_sp_toNat hpre hSt (by omega), sp_toNat (by omega)] <;>
        (try dsimp only) <;> omega
  obtain ⟨hinv', hv'⟩ := leaf_stack hpre hA hm hw hst hinv hv
  exact ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', hm.sameOutside_within hA.wf hw,
    fun a h => .inl (rest_sp hpre hSt hr2 hhi h)⟩

end

/-! ## The code's tests -/

section
variable [Kraken.Labels] {E : Env}

/-- `h`, as the code computes it. -/
theorem ev_h {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = BitVec.ofNat 64 (n / 2) := ev_hS h4 hn

/-- `n - h`, as the code computes it. -/
theorem ev_nh' {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))).eval E = BitVec.ofNat 64 (n - n / 2) :=
  ev_nh h4 hn

/-- `i + 1 = h`. -/
theorem c_end {i n : Nat} (h22 : E.vars 22 = BitVec.ofNat 64 i) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 22) (.lit 1)) (.bin .shr .W64 (.var 4) (.lit 1))).eval E =
      decide (i + 1 = n / 2) :=
  ev_eqN (by rw [ev_add, ev_var, ev_lit, h22, ofNat_add1]) (ev_h h4 hn) (by omega) (by omega)

/-- `i + 1 = n - h`. -/
theorem c_endR {i n : Nat} (h22 : E.vars 22 = BitVec.ofNat 64 i) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hi : i < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 22) (.lit 1))
      (.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1)))).eval E =
      decide (i + 1 = n - n / 2) :=
  ev_eqN (by rw [ev_add, ev_var, ev_lit, h22, ofNat_add1]) (ev_nh' h4 hn) (by omega) (by omega)

/-- The right half presorted: `n - h ≤ p0`. -/
theorem c_pre {p0 n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 p0) (h4 : E.vars 4 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hp : p0 < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 (.var 21) (.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))))).eval E =
      decide (n - n / 2 ≤ p0) := by
  rw [ev_not, ev_ultN (by rw [ev_var, h21]) (ev_nh' h4 hn) hp (by omega)]
  by_cases h : p0 < n - n / 2
  · simp [h]; omega
  · simp [h]; omega

/-- `i = 1`, by `24 i` (ghost 29). -/
theorem c_one {i : Nat} (h29 : E.vars 29 = BitVec.ofNat 64 (24 * i)) (hi : i < 2 ^ 32) :
    (SBool.cmp .eq .W64 (.var 29) (.lit 24)).eval E = decide (i = 1) := by
  rw [ev_eqN (x := 24 * i) (y := 24) (by rw [ev_var, h29]) rfl (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- The hole at `1`: `24 (p - 1) = 24`. -/
theorem c_p2 {p : Nat} (h25 : E.vars 25 = BitVec.ofNat 64 (24 * p)) (hp : 1 ≤ p) (hp' : p < 2 ^ 32) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var 25) (.lit 18446744073709551592)) (.lit 24)).eval E =
      decide (p = 2) := by
  rw [ev_eqN (x := 24 * (p - 1)) (y := 24) (by rw [ev_add, ev_var, ev_lit, h25]; exact ofNat_pred hp) rfl
    (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- `tmp` below the element before the hole. -/
theorem c_below {a b : Nat} (h26 : E.vars 26 = BitVec.ofNat 64 a) (h2 : E.load 2 16 8 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.var 26) (.load 2 16 8)).eval E = decide (a < b) :=
  ev_ultN (by rw [ev_var, h26]) (by rw [ev_load, h2]) ha hb

/-- `tmp` not below the element before it. -/
theorem c_key {a b : Nat} (h1 : E.load 1 16 8 = BitVec.ofNat 64 a) (h2 : E.load 2 16 8 = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 (.load 1 16 8) (.load 2 16 8))).eval E = !decide (a < b) := by
  rw [ev_not, ev_ultN (by rw [ev_load, h1]) (by rw [ev_load, h2]) ha hb]

end

/-! ## The exits after a step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **The left half sorted, the right half presorted: to the merge.** -/
theorem outL_mg (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σMg Sy) A mg 1 Sy (frD ++ rest) = true) (hr : toMg Sy spH (subL spH 24) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p0 : Nat} {L R : List T} (hD : LeftDone rt σ xs m0 i p0 L R st'.data) (hend : i + 1 = hl xs)
    (hpr : xs.length - hl xs ≤ p0) {n : Nat} (hn : 1 < rank n) : Next k S rt σ xs m0 n g st.data st' := by
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h0 := env0 hA hA0 (d := st.data)
  have hr4 : (A.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := (fixed45 hpre hA).1
  obtain ⟨hLp, hLs, hLsc⟩ := hD.sorted hpre hend
  obtain ⟨hRp, hRs, hRt⟩ := ins_over hD.insR (by rw [srcR_length]; omega)
  have hscR' := hD.scR
  rw [hRt] at hscR'
  obtain ⟨g', hA'⟩ := to_mg hpre hSt hA hA0 hdA hm hpc hok hr hrest
    (by rw [spH, ev_spH h0 hr4 (by omega)]) (by rw [ev_subL, spH, ev_spH h0 hr4 (by omega), endA_succ])
    (by have := hD.hi; omega) hD.base hD.v hLp hLs hRp hRs hLsc hscR'
  exact Next.to 10 hA' (μ_rank (n' := 10) (n := n) hn _ _ _ _)

/-- **The left half sorted: to the right half's head.** -/
theorem outL_ra (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true) (hr : toRa Sy (.var 21) vH spH p24 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p0 : Nat} {L R : List T} (g21 : g 21 = BitVec.ofNat 64 p0) (hD : LeftDone rt σ xs m0 i p0 L R st'.data)
    (hend : i + 1 = hl xs) (hpr : p0 < xs.length - hl xs) {n : Nat} (hn : 3 < rank n) :
    Next k S rt σ xs m0 n g st.data st' := by
  have hp01 : p0 = 1 ∨ p0 = 4 := by have := hD.hp0; unfold P0 at this; omega
  obtain ⟨g', hA'⟩ := left_to_ra hpre hSt hA hA0 hdA hm hpc hok hr hrest g21 (ev_p24 g21 hp01) hD hend hpr
  exact Next.to 7 hA' (μ_rank (n' := 7) (n := n) hn _ _ _ _)

/-- **To the left half's next element.** -/
theorem outL_la (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + la.i))
    (hok : edgeOk2 (σLa Sy) A la 1 Sy (frD ++ rest) = true)
    (hr : toLa Sy (.var 21) (addL (.var 22) 1) nx24 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p0 : Nat} {L R : List T} (g21 : g 21 = BitVec.ofNat 64 p0) (g22 : g 22 = BitVec.ofNat 64 i)
    (g29 : g 29 = BitVec.ofNat 64 (24 * i)) (hD : LeftDone rt σ xs m0 i p0 L R st'.data) (hnx : i + 1 < hl xs)
    {n : Nat} (hn : rank n = 5) (hin : (64 - i) * 2048 ≤ inner n g) : Next k S rt σ xs m0 n g st.data st' := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨g', hA', h22⟩ := left_to_la hpre hSt hA hA0 hdA hm hpc hok hr hrest g21
    (by rw [ev_addL, ev_var, Coarsen.envAt_vars, g22, ofNat_add1])
    (by rw [nx24, ev_add, ev_lit, ev_var, Coarsen.envAt_vars, g29, ofNat_24add]) hD hnx
  refine Next.to 4 hA' (μ_inner (n := n) (n' := 4) (hn.symm ▸ rfl) ?_ _ _)
  show (64 - min 64 (g' 22).toNat) * 2048 + 1000 < inner n g
  rw [h22, toNat_small (show i + 1 < 2 ^ 64 by omega)]
  omega

end

/-! ## The head -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **From the left half's head of step `i`**: `tmp = v[i]` to the scratch's `[i]`; not below `[i - 1]`, the next
element, the right half's head or the merge; else `[i - 1]` to `[i]` and the hole at `i - 1`. -/
theorem la_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 la (PLa rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 4 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hsc, g22, g29, g23, g24⟩, ⟨p0, R, hP0, hp0g, g21, hIR, hscR⟩⟩ :=
    hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  rw [hsl] at hil
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have hp0i : p0 ≤ i := by rw [g22, toNat_small (by omega)] at hp0g; exact hp0g
  have hp01 : p0 = 1 ∨ p0 = 4 := by unfold P0 at hP0; omega
  have h0 := env0 hA (A := la) rfl (d := st.data)
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g) (d := st.data) (B := la) rfl
  rw [g23, Nat.zero_add] at r1
  rw [g24] at r2
  have hLl : L.length = hl xs := hI.1.trans hsl
  have hLi : (L.take i).length = i := by simp only [List.length_take, hLl]; omega
  have hRp : 24 * (hl xs + (R.take p0).length) ≤ 1152 := by
    have := List.length_take_le' p0 R
    rw [hIR.1, srcR_length] at this
    omega
  -- the keys: `tmp`'s and the scratch's `[i - 1]`
  have hxi : xs.getD i default = L.getD i default := by
    rw [ins_get hI (by omega), srcL_get (by omega), Nat.zero_add]
  have k1 : (la.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 (L.getD i default).2.2 := by
    rw [load_key (K := tripleKey) (xs := xs) (i := i) r1 hv (by omega) (by rw [addr_add]), kb_eq, hxi]
  have k2 : (la.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 (L.getD (i - 1) default).2.2 := by
    rw [load_key (K := tripleKey) (xs := L.take i) r2 hsc (i := i - 1) (by omega)
      (by rw [← addr_add, el_add, show 0 + (i - 1) = 0 + i - 1 by omega]), kb_eq, getD_take (by omega)]
  have hti : (L.getD i default).2.2 < 2 ^ 64 := by
    rw [← hxi]; exact kw_lt (K := tripleKey) hv (by omega)
  have htp : (L.getD (i - 1) default).2.2 < 2 ^ 64 := by
    rw [← getD_take (n := i) (by omega)]; exact kw_lt (K := tripleKey) hsc (by omega)
  have ck := c_key (E := la.envAt k g st.data) k1 k2 hti htp
  have hr22 : (la.envAt k g st.data).vars 22 = BitVec.ofNat 64 i := g22
  have hr29 : (la.envAt k g st.data).vars 29 = BitVec.ofNat 64 (24 * i) := g29
  have hr21 : (la.envAt k g st.data).vars 21 = BitVec.ofNat 64 p0 := g21
  have hr4 : (la.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hpt : 24 * (0 + i - 1) + 48 ≤ 1152 := by omega
  -- the element `v[i]` the leaves store at the scratch's `[i]`
  have hx : TripleAt (la.envAt k g st.data).mem0 ((la.envAt k g st.data).base 1 + BitVec.ofNat 64 0)
      (xs.getD i default) := by rw [Env.base_eq r1]; exact elem_at hv (by omega)
  have hsrc1 : ∀ w, 8 * w < 24 → (ldW 1 w).eval (la.envAt k g st.data) = (la.envAt k g st.data).load 1 (0 + 8 * w) 8 :=
    fun w _ => by rw [Nat.zero_add]; rfl
  have ea : el (sp m0) (0 + i - 1) + BitVec.ofNat 64 24 = el (el (sp m0) 0) (L.take i).length := by
    rw [el_succ, el_el, hLi, show 0 + i - 1 + 1 = 0 + i by omega]
  -- not below: the next element, the right half's head, the merge
  have done : ∀ {Sy : SState} {st' : MachineState}, Match (la.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW 1) = true →
      (L.getD (i - 1) default).2.2 ≤ (L.getD i default).2.2 →
      LeftDone rt σ xs m0 i p0 L R st'.data ∧
        ∀ a, InLim (la.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hso, hrest⟩ := ins_leaf hpre hSt hA rfl hm r2 hpt hw hdf hinv hv
    have hput := put_elem tripleAt_moves tripleAt_mapped hm r2 hcp (by omega) hsrc1 hx
    rw [ea] at hput
    have hsc' := sp_eat_snoc hpre hSt h0 (by omega) (by rw [hLi]; exact r2) (by omega) hso hsc hput
    rw [hxi, getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc'
    refine ⟨⟨hb, hv', ?_, hsc', by omega, hP0, by omega, hIR,
      sp_eat_keep hpre hSt h0 r2 hpt hso hRp (.inr (by omega)) hscR⟩, hrest⟩
    have := ins_step (src := srcL xs) (h := i) (by omega) hI (Nat.le_refl i) (fun _ => hle) (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  -- below: `[i - 1]` to `[i]`, the hole at `i - 1`
  have hx2 : TripleAt (la.envAt k g st.data).mem0 ((la.envAt k g st.data).base 2 + BitVec.ofNat 64 0)
      (L.getD (i - 1) default) := by
    have := hsc (i - 1) (by omega)
    rw [List.getElem_take, ← getD_eq (by omega)] at this
    rw [Env.base_eq r2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show 0 + i - 1 = 0 + (i - 1) by omega, ← el_add]
    exact this
  have hsrc2 : ∀ w, 8 * w < 24 → (ldW 2 w).eval (la.envAt k g st.data) = (la.envAt k g st.data).load 2 (0 + 8 * w) 8 :=
    fun w _ => by rw [Nat.zero_add]; rfl
  have hole : ∀ {Sy : SState} {st' : MachineState}, Match (la.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW 2) = true →
      (L.getD i default).2.2 < (L.getD (i - 1) default).2.2 →
      LeftHole rt σ xs m0 i i p0 L R st'.data ∧
        ∀ a, InLim (la.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hlt
    obtain ⟨hb, hv', hso, hrest⟩ := ins_leaf hpre hSt hA rfl hm r2 hpt hw hdf hinv hv
    have hput := put_elem tripleAt_moves tripleAt_mapped hm r2 hcp (by omega) hsrc2 hx2
    rw [ea] at hput
    have hsc' := sp_eat_snoc hpre hSt h0 (by omega) (by rw [hLi]; exact r2) (by omega) hso hsc hput
    rw [← holeAt_first hi1 (by omega)] at hsc'
    exact ⟨⟨hb, hv', hI, hi1, hil, hi1, Nat.le_refl i, hsc', fun r h1 h2 => by
      obtain rfl : r = i - 1 := by omega
      exact hlt, hP0, hp0i, hIR, sp_eat_keep hpre hSt h0 r2 hpt hso hRp (.inr (by omega)) hscR⟩, hrest⟩
  have hx10 : (Sym.bin .add .W64 (.var 5) (x24 (.var 22))).eval (la.envAt k g st.data) = el (reg m0 .rdi) i := by
    rw [ev_add, ev_var, Coarsen.envAt_vars, e5, ev_x24n (by rw [ev_var]; exact hr22)]
  have hg22 : (g 22).toNat = i := by rw [g22, toNat_small (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLa
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element, the right half presorted: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr21 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := done hm (ww_edge okLaMg) cLa0 (by omega)
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okLaMg rLa0 hrest hD (by omega) (by omega) (by decide))
  · -- the last element: the right half's head
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr21 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := done hm (ww_edge okLaRa) cLa1 (by omega)
    exact .done _ (outL_ra hpre hSt hA rfl rfl hm hpc okLaRa rLa1 hrest g21 hD (by omega) (by omega) (by decide))
  · -- the next element
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := done hm (ww_edge okLaLa) cLa2 (by omega)
    exact .done _ (outL_la hpre hSt hA rfl rfl hm hpc okLaLa rLa2 hrest g21 g22 g29 hD (by omega) rfl
      (by simp only [inner, hg22]; omega))
  · -- below, `i = 1`: the hole at `0`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr29 (by omega), decide_eq_true_eq] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨hH, hrest⟩ := hole hm (ww_edge okLaLz) cLa3 c3
    subst c1
    obtain ⟨g', hA', h22⟩ := left_to_lz hpre hSt hA rfl rfl hm hpc (rest := [(2, 24, 48)]) okLaLz rLa3 hrest g21 g22
      g29 hx10 g29 k1 hH
    have hμ : μ 6 g' st'.data < μ 4 g st.data :=
      μ_inner (n := 4) (n' := 6) rfl (by simp only [inner, h22]; omega) _ _
    exact .done _ (Next.to 6 hA' hμ)
  · -- below: the hole at `i - 1`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr29 (by omega), decide_eq_false_iff_not] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨hH, hrest⟩ := hole hm (ww_edge okLaLb) cLa3 c3
    obtain ⟨g', hA', h22, h25⟩ := left_to_lb hpre hSt hA rfl rfl hm hpc (rest := [(2, 24, 48)]) okLaLb rLa3 hrest g21
      g22 g29 hx10 g29 k1 hH (by omega)
    have hμ : μ 5 g' st'.data < μ 4 g st.data := μ_inner (n := 4) (n' := 5) rfl
      (by simp only [inner, h22, h25, toNat_small (show 24 * i < 2 ^ 64 by omega)]; omega) _ _
    exact .done _ (Next.to 5 hA' hμ)

end

/-! ## The inner loop and the hole at `0` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **A scratch element a leaf stores at slot `j`**: its range `[lo, lo + 24)` of region `r` (the scratch's element `t`
on) the slot's bytes, the others kept. -/
theorem sp_eat_at (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {r t n lo : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[r]? = some (el (sp m0) t, n))
    {o j : Nat} (hpos : 24 * t + lo = 24 * (o + j)) {d d' : DataMem}
    (hso : SameOutside d d' (InLim E (frD ++ [(r, lo, lo + 24)]))) {M : List T} (hM : 24 * (o + M.length) ≤ 1152)
    (hjM : j < M.length) (hv : ElemsAt TripleAt 24 d (el (sp m0) o) M) {x : T}
    (hx : TripleAt d' (el (el (sp m0) o) j) x) : ElemsAt TripleAt 24 d' (el (sp m0) o) (M.set j x) :=
  ElemsAt.set tripleAt_local hv hx fun t' ht hout => by
    rw [addr_add]
    exact hso _ (sp_keep hpre hSt h0 hr (hi := lo + 24) (by omega) (by omega) (by omega))

omit [Host] in
omit [Host] in
/-- `tmp`'s words: `v[i]`'s first two, its key from ghost 26. -/
theorem tmp_src [Kraken.Labels] {E : Env} (h26 : E.vars 26 = E.load 1 16 8) :
    ∀ w, 8 * w < 24 → (tmpW w).eval E = E.load 1 (0 + 8 * w) 8 := by
  intro w hw
  rw [Nat.zero_add]
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2) with rfl | rfl | rfl
  · rfl
  · rfl
  · exact h26

/-- **`tmp` into the hole at `p - 1`** of a half's step `i`, the half from the scratch's element `o`: the step's
list, its first `i + 1` sorted, in the scratch. -/
theorem fillC (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtP k S xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data) {t n lo o i p : Nat} {src L : List T}
    (hr1 : (A.envAt k g st.data).regions[1]? = some (el (reg m0 .rdi) (o + i), 24))
    (hr2 : (A.envAt k g st.data).regions[2]? = some (el (sp m0) t, n)) (hpos : 24 * t + lo = 24 * (o + (p - 1)))
    (hn : lo + 24 ≤ n) (hw : writesWithin Sy (frD ++ [(2, lo, lo + 24)]) = true) (hcp : cpW Sy 2 lo tmpW = true)
    (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs)
    (h26 : (A.envAt k g st.data).vars 26 = (A.envAt k g st.data).load 1 16 8)
    (hI : Ins src L i) (hil : i < src.length) (hoi : o + i < xs.length)
    (hsg : src.getD i default = xs.getD (o + i) default) (hM : 24 * (o + i + 1) ≤ 1152) (hp1 : 1 ≤ p) (hpi : p ≤ i)
    (hsc : EAt st.data (el (sp m0) o) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)))
    (hlt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2)
    (hle : 1 < p → (L.getD (p - 2) default).2.2 ≤ (L.getD i default).2.2) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧ Ins src (holeAt L (p - 1) i (L.getD i default)) (i + 1) ∧
      EAt st'.data (el (sp m0) o) ((holeAt L (p - 1) i (L.getD i default)).take (i + 1)) ∧
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (frD ++ [(2, lo, lo + 24)])) ∧
      ∀ a, InLim (A.envAt k g st.data) [(2, lo, lo + 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
  have hLl : L.length = src.length := hI.1
  have h0 := env0 hA hA0 (d := st.data)
  have hpt : 24 * t + (lo + 24) ≤ 1152 := by omega
  obtain ⟨hb, hv', hso, hrest⟩ := ins_leaf hpre hSt hA hA0 hm hr2 hpt hw hdf hinv hv
  have hxi : xs.getD (o + i) default = L.getD i default := by rw [ins_get hI hil, hsg]
  have hx : TripleAt (A.envAt k g st.data).mem0 ((A.envAt k g st.data).base 1 + BitVec.ofNat 64 0)
      (L.getD i default) := by rw [Env.base_eq hr1, ← hxi]; exact elem_at hv hoi
  have hput := put_elem tripleAt_moves tripleAt_mapped hm hr2 hcp hn (tmp_src h26) hx
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) (show i < L.length by omega)
  have ea : el (sp m0) t + BitVec.ofNat 64 lo = el (el (sp m0) o) (p - 1) := by
    rw [el_el]
    show sp m0 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 lo = sp m0 + BitVec.ofNat 64 (24 * (o + (p - 1)))
    rw [addr_add, hpos]
  rw [ea] at hput
  have hsc' := sp_eat_at hpre hSt h0 hr2 (o := o) (j := p - 1) (by omega) hso (by rw [hHl]; omega) (by omega) hsc
    hput
  rw [holeAt_take_set (by omega) (by omega)] at hsc'
  refine ⟨hb, hv', ins_step hil hI (by omega) (fun h => ?_) hlt, hsc', hso, hrest⟩
  rw [show p - 1 - 1 = p - 2 by omega]
  exact hle (by omega)

/-- **The hole one place left** in a half's step `i`, the half from the scratch's element `o`: the scratch's
`[p - 2]` to `[p - 1]`, `tmp` below it. -/
theorem moveC (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtP k S xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data) {n o i p : Nat} {L : List T}
    (hr2 : (A.envAt k g st.data).regions[2]? = some (el (sp m0) (o + (p - 2)), n)) (hn : 48 ≤ n)
    (hw : writesWithin Sy (frD ++ [(2, 24, 48)]) = true) (hcp : cpW Sy 2 24 (ldW 2) = true)
    (hdf : st.data.df = false) (hinv : rt.Inv σ st.data.dmem) (hv : EAt st.data (reg m0 .rdi) xs)
    (hil : i < L.length) (hM : 24 * (o + i + 1) ≤ 1152) (hp2 : 2 ≤ p) (hpi : p ≤ i)
    (hsc : EAt st.data (el (sp m0) o) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)))
    (hlt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2)
    (hbelow : (L.getD i default).2.2 < (L.getD (p - 2) default).2.2) :
    Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧
      EAt st'.data (el (sp m0) o) ((holeAt L (p - 1 - 1) i (L.getD (p - 1 - 1) default)).take (i + 1)) ∧
      (∀ r, p - 1 - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2) ∧
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (frD ++ [(2, 24, 48)])) ∧
      ∀ a, InLim (A.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
  have h0 := env0 hA hA0 (d := st.data)
  have hpt : 24 * (o + (p - 2)) + (24 + 24) ≤ 1152 := by omega
  obtain ⟨hb, hv', hso, hrest⟩ := ins_leaf hpre hSt hA hA0 hm hr2 hpt hw hdf hinv hv
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) hil
  -- the scratch's `[p - 2]`: `L[p - 2]`
  have hx : TripleAt (A.envAt k g st.data).mem0 ((A.envAt k g st.data).base 2 + BitVec.ofNat 64 0)
      (L.getD (p - 2) default) := by
    have := hsc (p - 2) (by omega)
    rw [← getD_eq (by omega), holeAt_take_get (by omega) (by omega) hil] at this
    rw [Env.base_eq hr2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have e : off (el (sp m0) o) (24 * (p - 2)) = el (sp m0) (o + (p - 2)) := el_el _ _ _
    rw [e] at this
    exact this
  have hput := put_elem tripleAt_moves tripleAt_mapped hm hr2 hcp (by omega)
    (fun w _ => by rw [Nat.zero_add]; rfl) hx
  have ea : el (sp m0) (o + (p - 2)) + BitVec.ofNat 64 24 = el (el (sp m0) o) (p - 1) := by
    rw [el_succ, el_el]; congr 1; omega
  rw [ea] at hput
  have hsc' := sp_eat_at hpre hSt h0 hr2 (o := o) (j := p - 1) (lo := 24) (by omega) hso (by rw [hHl]; omega)
    (by omega) hsc hput
  rw [holeAt_take_set (by omega) hil, show p - 2 = p - 1 - 1 by omega, holeAt_shift (by omega) (by omega) hil] at hsc'
  refine ⟨hb, hv', hsc', fun r h1 h2 => ?_, hso, hrest⟩
  rcases Nat.lt_or_ge r (p - 1) with h | h
  · obtain rfl : r = p - 1 - 1 := by omega
    rw [show p - 1 - 1 = p - 2 by omega]
    exact hbelow
  · exact hlt r h h2

/-- The right half's presorted part kept by a leaf that writes the scratch's left half. -/
theorem keepR (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {t n lo : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[2]? = some (el (sp m0) t, n))
    (hlo : 24 * t + (lo + 24) ≤ 24 * hl xs) {d d' : DataMem}
    (hso : SameOutside d d' (InLim E (frD ++ [(2, lo, lo + 24)]))) {p0 : Nat} {R : List T}
    (hIR : Ins (srcR xs) R p0) (hscR : ElemsAt TripleAt 24 d (el (sp m0) (hl xs)) (R.take p0)) :
    ElemsAt TripleAt 24 d' (el (sp m0) (hl xs)) (R.take p0) := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have := List.length_take_le' p0 R
  rw [hIR.1, srcR_length] at this
  exact sp_eat_keep hpre hSt h0 hr (by omega) hso (by omega) (.inr (by omega)) hscR

/-- **From the left half's inner loop**, the hole at `p - 1 ≥ 1`: `tmp` below the scratch's `[p - 2]`, the hole one
place left (to `0`, `lz`); else `tmp` into it, and the next element, the right half's head or the merge. -/
theorem lb_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 lb (PLb rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 5 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨p, hp2, i, L, hi1, hil, hI, hp1, hpi, hsc, g22, g29, g23, g25, g26, g24, hlt⟩,
    ⟨p0, R, hP0, hp0g, g21, hIR, hscR⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  rw [hsl] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hp0i : p0 ≤ i := by rw [g22, toNat_small (by omega)] at hp0g; exact hp0g
  have hLl : L.length = hl xs := hI.1.trans hsl
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g) (d := st.data) (B := lb) rfl
  rw [g23, Nat.zero_add] at r1
  rw [g24, Nat.zero_add] at r2
  have hxi : xs.getD i default = L.getD i default := by
    rw [ins_get hI (by omega), srcL_get (by omega), Nat.zero_add]
  have hti : (L.getD i default).2.2 < 2 ^ 64 := by rw [← hxi]; exact kw_lt (K := tripleKey) hv (by omega)
  have k1 : (lb.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 (L.getD i default).2.2 := by
    rw [load_key (K := tripleKey) (xs := xs) (i := i) r1 hv (by omega) (by rw [addr_add]), kb_eq, hxi]
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) (show i < L.length by omega)
  have hHp : ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)).getD (p - 2) default =
      L.getD (p - 2) default := holeAt_take_get (by omega) (by omega) (by omega)
  have k2 : (lb.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 (L.getD (p - 2) default).2.2 := by
    rw [load_key (K := tripleKey) r2 hsc (i := p - 2) (by omega) (by rw [← addr_add, el_add, Nat.zero_add]), kb_eq,
      hHp]
  have htp : (L.getD (p - 2) default).2.2 < 2 ^ 64 := by
    rw [← hHp]; exact kw_lt (K := tripleKey) hsc (by omega)
  have hr4 : (lb.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr21 : (lb.envAt k g st.data).vars 21 = BitVec.ofNat 64 p0 := g21
  have hr22 : (lb.envAt k g st.data).vars 22 = BitVec.ofNat 64 i := g22
  have hr25 : (lb.envAt k g st.data).vars 25 = BitVec.ofNat 64 (24 * p) := g25
  have hr26 : (lb.envAt k g st.data).vars 26 = BitVec.ofNat 64 (L.getD i default).2.2 := g26
  have ck := c_below hr26 k2 hti htp
  have hg22 : (g 22).toNat = i := by rw [g22, toNat_small (by omega)]
  have hg25 : (g 25).toNat = 24 * p := by rw [g25, toNat_small (by omega)]
  have h10 : (Sym.var 23).eval (lb.envAt k g st.data) = el (reg m0 .rdi) i := by
    rw [ev_var, Coarsen.envAt_vars, g23, Nat.zero_add]
  have h11 : (subL (.var 25) 24).eval (lb.envAt k g st.data) = BitVec.ofNat 64 (24 * (p - 1)) := by
    rw [ev_subL, ev_var, hr25]; exact ofNat_pred (by omega)
  have h0 := env0 hA (A := lb) rfl (d := st.data)
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match (lb.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 24 + 24)]) = true → cpW Sy 2 24 tmpW = true →
      (L.getD (p - 2) default).2.2 ≤ (L.getD i default).2.2 →
      LeftDone rt σ xs m0 i p0 (holeAt L (p - 1) i (L.getD i default)) R st'.data ∧
        ∀ a, InLim (lb.envAt k g st.data) [(2, 24, 24 + 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hI', hsc', hso, hrest⟩ := fillC hpre hSt hA rfl hm (o := 0) (t := p - 2)
      (by rw [Nat.zero_add]; exact r1) r2 (by omega) (by decide) hw hcp hdf hinv hv (hr26.trans k1.symm) hI
      (by omega) (by omega) (srcL_get (by omega)) (by omega) hp1 hpi hsc hlt (fun _ => hle)
    exact ⟨⟨hb, hv', hI', hsc', by omega, hP0, by omega, hIR, keepR hpre hSt h0 r2 (by omega) hso hIR hscR⟩, hrest⟩
  have move : ∀ {Sy : SState} {st' : MachineState}, Match (lb.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW 2) = true →
      (L.getD i default).2.2 < (L.getD (p - 2) default).2.2 →
      LeftHole rt σ xs m0 i (p - 1) p0 L R st'.data ∧
        ∀ a, InLim (lb.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hbl
    obtain ⟨hb, hv', hsc', hlt', hso, hrest⟩ := moveC hpre hSt hA rfl hm (o := 0) (by rw [Nat.zero_add]; exact r2)
      (by decide) hw hcp hdf hinv hv (by omega) (by omega) hp2 hpi hsc hlt hbl
    exact ⟨⟨hb, hv', hI, hi1, by omega, by omega, by omega, hsc', hlt', hP0, hp0i, hIR,
      keepR hpre hSt h0 r2 (lo := 24) (by omega) hso hIR hscR⟩, hrest⟩
  have hin : (64 - i) * 2048 ≤ inner 5 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLb
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below, the hole at `1`: to `0`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr25 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [ck, decide_eq_true_eq] at c2
    obtain ⟨hH, hrest⟩ := move hm (ww_edge okLbLz) cLb0 c2
    subst c1
    obtain ⟨g', hA', h22⟩ := left_to_lz hpre hSt hA rfl rfl hm hpc okLbLz rLb0 hrest g21 g22 g29 h10 h11 g26 hH
    have hμ : μ 6 g' st'.data < μ 5 g st.data :=
      μ_inner (n := 5) (n' := 6) rfl (by simp only [inner, h22, hg25]; omega) _ _
    exact .done _ (Next.to 6 hA' hμ)
  · -- below: the hole one place left
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr25 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [ck, decide_eq_true_eq] at c2
    obtain ⟨hH, hrest⟩ := move hm (ww_edge okLbLb) cLb0 c2
    obtain ⟨g', hA', h22, h25⟩ := left_to_lb hpre hSt hA rfl rfl hm hpc okLbLb rLb0 hrest g21 g22 g29 h10 h11 g26 hH
      (by omega)
    have hμ : μ 5 g' st'.data < μ 5 g st.data := μ_inner (n := 5) (n' := 5) rfl
      (by simp only [inner, h22, h25, hg25, toNat_small (show 24 * (p - 1) < 2 ^ 64 by omega)]; omega) _ _
    exact .done _ (Next.to 5 hA' hμ)
  · -- not below, the last element, the right half presorted: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr21 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okLbMg) cLb1 (by omega)
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okLbMg rLb1 hrest hD (by omega) (by omega) (by decide))
  · -- not below, the last element: the right half's head
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    have c3 := hc.2.2.1
    dsimp only at c3
    rw [c_pre hr21 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okLbRa) cLb2 (by omega)
    exact .done _ (outL_ra hpre hSt hA rfl rfl hm hpc okLbRa rLb2 hrest g21 hD (by omega) (by omega) (by decide))
  · -- not below: the next element
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okLbLa) cLb3 (by omega)
    exact .done _ (outL_la hpre hSt hA rfl rfl hm hpc okLbLa rLb3 hrest g21 g22 g29 hD (by omega) rfl hin)

/-- **From the left half's hole at `0`**: `tmp` into it, and the next element, the right half's head or the
merge. -/
theorem lz_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 lz (PLz rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 6 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hp1, hpi, hsc, g22, g29, g23, g25, g26, g24, hlt⟩,
    ⟨p0, R, hP0, hp0g, g21, hIR, hscR⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  rw [hsl] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hp0i : p0 ≤ i := by rw [g22, toNat_small (by omega)] at hp0g; exact hp0g
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g) (d := st.data) (B := lz) rfl
  rw [g23, Nat.zero_add] at r1
  rw [g24, show 0 + (1 - 2) = 0 from rfl] at r2
  have hxi : xs.getD i default = L.getD i default := by
    rw [ins_get hI (by omega), srcL_get (by omega), Nat.zero_add]
  have k1 : (lz.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 (L.getD i default).2.2 := by
    rw [load_key (K := tripleKey) (xs := xs) (i := i) r1 hv (by omega) (by rw [addr_add]), kb_eq, hxi]
  have hr4 : (lz.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr21 : (lz.envAt k g st.data).vars 21 = BitVec.ofNat 64 p0 := g21
  have hr22 : (lz.envAt k g st.data).vars 22 = BitVec.ofNat 64 i := g22
  have hr26 : (lz.envAt k g st.data).vars 26 = BitVec.ofNat 64 (L.getD i default).2.2 := g26
  have hg22 : (g 22).toNat = i := by rw [g22, toNat_small (by omega)]
  have h0 := env0 hA (A := lz) rfl (d := st.data)
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match (lz.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 0, 0 + 24)]) = true → cpW Sy 2 0 tmpW = true →
      LeftDone rt σ xs m0 i p0 (holeAt L (1 - 1) i (L.getD i default)) R st'.data ∧
        ∀ a, InLim (lz.envAt k g st.data) [(2, 0, 0 + 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp
    obtain ⟨hb, hv', hI', hsc', hso, hrest⟩ := fillC hpre hSt hA rfl hm (o := 0) (t := 0) (p := 1)
      (by rw [Nat.zero_add]; exact r1) r2 (by omega) (by decide) hw hcp hdf hinv hv (hr26.trans k1.symm) hI
      (by omega) (by omega) (srcL_get (by omega)) (by omega) hp1 hpi hsc hlt (fun h => absurd h (by decide))
    exact ⟨⟨hb, hv', hI', hsc', by omega, hP0, by omega, hIR, keepR hpre hSt h0 r2 (by omega) hso hIR hscR⟩, hrest⟩
  have hin : (64 - i) * 2048 ≤ inner 6 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLz ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_pre hr21 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okLzMg) cLz0
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okLzMg rLz0 hrest hD (by omega) (by omega) (by decide))
  · have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_pre hr21 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okLzRa) cLz1
    exact .done _ (outL_ra hpre hSt hA rfl rfl hm hpc okLzRa rLz1 hrest g21 hD (by omega) (by omega) (by decide))
  · have c2 := hc.1
    dsimp only at c2
    rw [c_end hr22 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okLzLa) cLz2
    exact .done _ (outL_la hpre hSt hA rfl rfl hm hpc okLzLa rLz2 hrest g21 g22 g29 hD (by omega) rfl hin)

end

end

end ProverAsm.Bus.X64.Sort.SmallP
