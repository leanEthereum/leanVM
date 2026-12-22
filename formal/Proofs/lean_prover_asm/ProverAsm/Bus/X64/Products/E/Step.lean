module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.E.Facts
public import ProverAsm.Bus.X64.Products.E.Walks
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `gkr::prove_products_with`: `E`'s steps

- `stop_at`: a leaf at a call of a stop entry (9044, 9106) reaches the stop;
- the `Leaves`' ghosts and `D` an edge gives (`σL` first): `onesG_σL`, `D_σL`;
- `f_j0`: from `f`, the first `ones` empty, to `j0`.
-/

namespace ProverAsm.Bus.X64.Products.E

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (load_usize)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- `At2` under a weaker fact. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.mapP (hA : At2 k m0 fsz Out H A P g st) (h : P g st.data → P' g st.data) :
    At2 k m0 fsz Out H A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h hA.p⟩

end

/-- `f` is a standard cut. -/
theorem f_std : Std f :=
  ⟨⟨[], (List.append_nil _).symm⟩, rfl, ⟨[], rfl⟩, ⟨[], (List.append_nil _).symm⟩, rfl⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf at a call of a stop entry** (`panic_fmt` at 9044, `handle_error` at 9106), RSP the local
area's base: the run reaches the stop. -/
theorem stop_at (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0))
    {d : Nat} (hd : d = 9044 ∨ d = 9106) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨hl64, hl1, hl2⟩ := hA.p.1.loc
  have hr : rspOf st'.data = g 24 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
    rw [hAs.base (by omega)]
    exact BitVec.add_zero _
  have h9 : (A.envAt k g st.data).regions[9]? = some (g 25, 8) := hAs.region g (by omega)
  have hmap : Mapped st'.data.dmem (rspOf st'.data - 8#64) 8 := fun i hi => by
    rw [hr, show g 24 - 8#64 = g 25 from hA.p.1.ret.symm]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 9 _ _ h9 i hi)
  have h8 : 8 ≤ (rspOf st'.data).toNat := by have := (pre_stack hpre).1; rw [hr]; omega
  rcases hd with rfl | rfl
  · exact stop_call hp wStop9044 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop9106 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- A standard cut's region 1 is the `Leaves`. -/
theorem leaves_r1 {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) (d : MachineData) :
    (A.envAt k g d).regions[1]? = some (reg m0 .rsi, 288) := by
  have e : (A.envAt k g d).regions[1]? = some (g 4, 288) := hAs.region g (by omega)
  rw [e, show g 4 = reg m0 .rsi from hfx.regs .rsi]

/-- The `Leaves`' words a standard cut's edge loads (`σL`): each tree's `ones`, the values' length. -/
theorem onesG_σL {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData}
    (hl : LeavesIn a m0 d.dmem) (rest : List (Nat × Sym)) :
    OnesG a (gOf (σL ++ rest) (A.envAt k g d)) := by
  have hr1 := leaves_r1 (k := k) hAs hfx d
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨hlen, hptr, -⟩ := hl.words t
    have el : gOf (σL ++ rest) (A.envAt k g d) (420 + t.val) = (A.envAt k g d).load 1 (88 + 96 * t.val) 8 := by
      fin_cases t <;> rfl
    have ep : gOf (σL ++ rest) (A.envAt k g d) (424 + t.val) = (A.envAt k g d).load 1 (80 + 96 * t.val) 8 := by
      fin_cases t <;> rfl
    rw [el, ep, load_usize hr1 hlen, load_usize hr1 hptr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨rfl, rfl⟩
  · have hv := (hl.words 0).2.2
    show ((A.envAt k g d).load 1 16 8).toNat = _
    rw [load_usize hr1 hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1]

/-- `D` as an edge gives it (ghost 26, `dS` after `σL`). -/
theorem D_σL (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {A : Cut2} (hAs : Std A)
    {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hl : LeavesIn a m0 d.dmem)
    (rest : List (Nat × Sym)) : (gOf (σL ++ (26, dS) :: rest) (A.envAt k g d) 26).toNat = a.D := by
  have hv := (hl.words 0).2.2
  have e : gOf (σL ++ (26, dS) :: rest) (A.envAt k g d) 26 = dS.eval (A.envAt k g d) := rfl
  have hx : ((A.envAt k g d).load 1 16 8).toNat = (a.leaves 0).values.length := by
    rw [load_usize (leaves_r1 hAs hfx d) hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1]
  rw [e, hpre.2.2.2.2.2.2.2.1, ← hx]
  exact dS_toNat ((A.envAt k g d).load 1 16 8)

/-- A leaf's writes in the frame, the local area or the return slot (`StackLim`) are the entry's stack. -/
theorem stackLim_scratch (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hb : Base m0 g d)
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, StackLim q = true) {x : BitVec 64}
    (h : InLim (A.envAt k g d) lim x) : scratchRet m0 S x := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  have hl8 : (g 24 - BitVec.ofNat 64 8).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  have h48 := rsp_sub_toNat hs (n := 48) (by omega)
  obtain ⟨⟨r, lo, hi⟩, hq, b, sz, hrb, h1, h2⟩ := h
  have hq' := hlim _ hq
  rw [scratchRet_iff hs]
  simp only [StackLim, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with (⟨rfl, hn⟩ | ⟨rfl, hn⟩) | ⟨rfl, hn⟩
  · have e : (A.envAt k g d).regions[0]? = some (g 17, 56) := hAs.region g (by omega)
    rw [e, hfx.base_eq] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    simp only at h1 h2
    omega
  · have e : (A.envAt k g d).regions[8]? = some (g 24, 3072) := hAs.region g (by omega)
    rw [e] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    simp only at h1 h2
    omega
  · have e : (A.envAt k g d).regions[9]? = some (g 25, 8) := hAs.region g (by omega)
    rw [e] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    simp only at h1 h2
    rw [hb.ret, hl8] at h1 h2
    omega

omit [Host] in
/-- `edgeOk2`'s writes check. -/
theorem writes_of_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- **`f → j0`**, the first `ones` empty: its block the dangling `8`. -/
theorem f_j0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) f (PF rt σ0 m0 a) g st)
    (hm : Match (f.envAt k g st.data) wkF.S3 st'.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 0) (onesLen 0)) (.lit 0)).eval (f.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + j0.i)) :
    ∃ g', At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) j0 (PE rt σ0 m0 a 1) g' st' := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PF rt σ0 m0 a g d) fun h => ⟨h.base, h⟩
  have hpf := hA.p
  have hfx := hA.fixed
  let env := f.envAt k g st.data
  have hso := hm.sameOutside_within hA.wf (writes_of_edge okFJ0)
  have hR : ∀ x, InLim env [(8, 0, 3072)] x → scratchRet m0 S x :=
    fun x h => stackLim_scratch hpre hS f_std hfx hpf.base (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; rfl) h
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hlv : LeavesIn a m0 st'.data.dmem := hpf.leaves.stack hpre hso hR
  have hones := onesG_σL (k := k) f_std hfx hpf.leaves [(26, dS), (28, .lit 8)]
  have h0 : (a.leaves 0).ones = [] := by
    have hz := (LayoutTables.zero_test (onesLen 0) hc).mp rfl
    obtain ⟨hlen, -⟩ := hones.1 0
    have e : gOf (σL ++ [(26, dS), (28, .lit 8)]) env 420 = (onesLen 0).eval env := rfl
    rw [show (420 + (0 : Fin 3).val) = 420 from rfl, e, hz] at hlen
    exact List.length_eq_zero_iff.mp (by rw [← hlen]; rfl)
  refine ⟨_, (pstep hpre hS f_std cut2_std hA' hm hpc okFJ0 (by decide)
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact .inl rfl)
    (fresh2_none (by show (baseRs ++ constRs ++ []).length ≤ 24; rw [List.append_nil, baseRs_constRs_length]))
    (fun q hq => by simp [cut2] at hq)
    (fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil))
    (Q' := PE rt σ0 m0 a 1) ?_).mapP fun h => h.2⟩
  refine ⟨Base.next (fun j hj => gOf_base (by decide) hj) hpf.base (hm.df.trans hpf.base.df), hones, hlv,
    D_σL hpre f_std hfx hpf.leaves [(28, .lit 8)], σ0,
    rtAt_stack hpre hpf.rt hso hk hR, fun b h => h, fun t ht => ?_⟩
  obtain rfl : t = 0 := Fin.ext (by omega)
  exact .inl ⟨h0, rfl⟩

end

end

end ProverAsm.Bus.X64.Products.E
