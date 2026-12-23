module

public import ProverAsm.Bus.X64.Products.Stops
public import ProverAsm.Bus.X64.Products.E.Facts
public import ProverAsm.Bus.X64.Products.E.Walks
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `gkr::prove_products_with`: `E`'s steps

- `stop_at`: a leaf at a call of a stop entry (9044, 9106) reaches the stop (`panic_leaf`);
- the `Leaves`' ghosts and `D` an edge gives (`σL` first): `onesG_σL`, `D_σL`;
- `f_j0`: from `f`, the first `ones` empty, to `j0`;
- `f_pm0`: from `f`, the first `ones` nonempty, `malloc(16 n)` to `c0.pmC`.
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
  ⟨⟨[], (List.append_nil _).symm⟩, rfl, ⟨[], rfl⟩, ⟨[], (List.append_nil _).symm⟩, ⟨[], rfl⟩⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf at a call of a stop entry** (`panic_fmt` at 9044, `handle_error` at 9106), RSP the local
area's base: the run reaches the stop. -/
theorem stop_at (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0))
    {d : Nat} (hd : d = 9044 ∨ d = 9106) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  panic_leaf hp hpre hS hAs hA hm hrsp (by rcases hd with rfl | rfl <;> decide) hpc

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

theorem gOf_var {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : sv σ j = .var j) : gOf σ env j = env.vars j := by
  unfold gOf; rw [h]; rfl

/-- **The `Leaves`' ghosts at an edge** whose each of 420 to 426 is kept or loaded again (`σL`'s). -/
theorem onesG_of {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData}
    (hl : LeavesIn a m0 d.dmem) (hg : OnesG a g) {σ : List (Nat × Sym)}
    (hσ : ∀ i < 7, sv σ (420 + i) = .var (420 + i) ∨ sv σ (420 + i) = sv σL (420 + i)) :
    OnesG a (gOf σ (A.envAt k g d)) := by
  have hL := onesG_σL (k := k) hAs hfx hl []
  have e : ∀ i < 7, gOf σ (A.envAt k g d) (420 + i) = g (420 + i) ∨
      gOf σ (A.envAt k g d) (420 + i) = gOf (σL ++ []) (A.envAt k g d) (420 + i) := fun i hi =>
    (hσ i hi).imp (fun h => gOf_var h) fun h => by unfold gOf; rw [h, List.append_nil]
  refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
  · rcases e t.val (by omega) with h | h <;> rw [h]
    · exact (hg.1 t).1
    · exact (hL.1 t).1
  · have h' := e (4 + t.val) (by omega)
    rw [show 420 + (4 + t.val) = 424 + t.val by omega] at h'
    rcases h' with h | h <;> rw [h]
    · exact (hg.1 t).2
    · exact (hL.1 t).2
  · rcases e 3 (by omega) with h | h <;> rw [h]
    · exact hg.2
    · exact hL.2

/-- **`PE` at the leaf of an edge from `f`**: `D` set (`dS`), the `Leaves`' ghosts loaded (`σL`),
writes to the stack only, no clone done. -/
theorem pe_f (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) f (PF rt σ0 m0 a) g st)
    {Sy : SState} (hm : Match (f.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hlim : ∀ q ∈ lim, StackLim q = true) {rest : List (Nat × Sym)}
    (hkeys : KeepsBase (σL ++ (26, dS) :: rest) = true) :
    PE rt σ0 m0 a 0 (gOf (σL ++ (26, dS) :: rest) (f.envAt k g st.data)) st'.data := by
  have hpf := hA.p
  have hfx := hA.fixed
  have hso := hm.sameOutside_within hA.wf hw
  have hR : ∀ x, InLim (f.envAt k g st.data) lim x → scratchRet m0 S x :=
    fun x h => stackLim_scratch hpre hS f_std hfx hpf.base hlim h
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  exact ⟨Base.next (fun j hj => gOf_base hkeys hj) hpf.base (hm.df.trans hpf.base.df),
    onesG_σL f_std hfx hpf.leaves _, hpf.leaves.stack hpre hso hR, D_σL hpre f_std hfx hpf.leaves rest, σ0,
    rtAt_stack hpre hpf.rt hso hk hR, psPre_stack hpre hpf.ps hk hso hR, fun b h => h,
    fun t ht => absurd ht (Nat.not_lt_zero _)⟩

/-- **`PE` at the leaf of an edge from a join**: its ghosts `D`, the clones' blocks kept, each of the
`Leaves`' kept or loaded again; writes to the stack only. -/
theorem pe_j (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {n : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (PE rt σ0 m0 a n) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hlim : ∀ q ∈ lim, StackLim q = true)
    {σ : List (Nat × Sym)} (hkeys : KeepsBase σ = true)
    (hσ : ∀ i < 7, sv σ (420 + i) = .var (420 + i) ∨ sv σ (420 + i) = sv σL (420 + i))
    (hD : sv σ 26 = .var 26) (hblk : ∀ t : Fin 3, t.val < n → sv σ (blkG t) = .var (blkG t)) :
    PE rt σ0 m0 a n (gOf σ (A.envAt k g st.data)) st'.data := by
  have hpe := hA.p
  have hfx := hA.fixed
  have hso := hm.sameOutside_within hA.wf hw
  have hR : ∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x :=
    fun x h => stackLim_scratch hpre hS hAs hfx hpe.base hlim h
  exact hpe.stack hpre (Base.next (fun j hj => gOf_base hkeys hj) hpe.base (hm.df.trans hpe.base.df))
    (onesG_of hAs hfx hpe.leaves hpe.ones hσ) (gOf_var hD) (fun t ht => gOf_var (hblk t ht))
    (hm.kept_ro hA.wf) hso hR

/-- **An edge to the next join**, tree `t`'s `ones` empty: its block the dangling `8`; `PE` at the
leaf with `t` clones done gives `t + 1` at `B`. -/
theorem skip_step (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) (hAd : A.dirty.tail = []) (hBn : B.rs.length ≤ 24)
    (hBa : B.aliases.tail = []) (hBb : B.bounds.drop 17 = []) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 24 Sy lim = true)
    (hkeys : KeepsBase σ = true) (hlim : ∀ q ∈ lim, StackLim q = true) (t : Fin 3)
    (hpe : PE rt σ0 m0 a t.val (gOf σ (A.envAt k g st.data)) st'.data)
    (h8 : gOf σ (A.envAt k g st.data) (blkG t) = 8#64) (h0 : (a.leaves t).ones = []) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (PE rt σ0 m0 a (t.val + 1))
      (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨σ', hrt, hps, hl, hc⟩ := hpe.rt
  refine (pstep hpre hS hAs hBs hA hm hpc hok hkeys
    (fun q hq => by simp only [hAd, List.nil_append] at hq; exact .inl (hlim q hq))
    (fresh2_none hBn) (fun q hq => by rw [hBa] at hq; cases hq) (fun q hq => by rw [hBb] at hq; cases hq)
    (Q' := PE rt σ0 m0 a (t.val + 1))
    ⟨hpe.base, hpe.ones, hpe.leaves, hpe.D, σ', hrt, hps, hl, fun t' ht' => ?_⟩).mapP fun h => h.2
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h | h
  · exact hc t' h
  · obtain rfl : t' = t := Fin.ext h
    exact .inl ⟨h0, h8⟩

omit [Host] in
/-- A `ones` buffer's bytes do not wrap past zero: `16 n < 2 ^ 64`. -/
theorem ones_lt {d : DataMem} (hl : LeavesIn a m0 d) (t : Fin 3) : 16 * (a.leaves t).ones.length < 2 ^ 64 := by
  obtain ⟨-, -, -, ⟨cap, -, -, -, -, -, hp0, -⟩, -, hrg⟩ := hl t
  have h1 : (a.bufs t).ones.1.toNat ≠ 0 := fun h => hp0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have := hrg.1
  unfold NoWrap at this
  omega

/-- RDI at a `malloc` leaf: `16 n` when the leaf has it `x << 4`, `x` holding `n`. -/
theorem rdi_shl4 {env : Env} {Sy : SState} {d1 : MachineData} (hm : Match env Sy d1) {x : Sym}
    (hrdi : Sy.reg .rdi = some (shl4 x)) {n : Nat} (hx : (x.eval env).toNat = n) (hlt : 16 * n < 2 ^ 64) :
    (reg d1 .rdi).toNat = 16 * n := by
  rw [show reg d1 .rdi = _ from hm.regs .rdi _ hrdi]
  have hsc : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  have e2 : x.eval env = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  show (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 4)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, hsc, e2, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

omit [Host] in
/-- `callOk2`'s writes check. -/
theorem writes_of_call {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {Sy : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p Sy lim clim cp = true) : writesWithin Sy lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- RSP at a call leaf from a standard cut whose state has it 8 below the local area's base. -/
theorem rsp_call {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} {d : MachineData} {Sy : SState}
    {d1 : MachineData} (hm : Match (A.envAt k g d) Sy d1) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) :
    rspOf d1 = g 24 - 8#64 := by
  rw [show rspOf d1 = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g d).base 8 + BitVec.ofInt 64 (-8) = _
  rw [hAs.base (by omega), show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.sub_eq_add_neg]
  rfl

/-- **A callee's stack apart from the cut's regions**, the callee entered by a call from the local
area's base: the local area and its return slot above it, a region not born outside the outer
memory, a born one off the stack (`hborn`). -/
theorem callee_apart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st) {d1 : MachineData}
    (hr : rspOf d1 = g 24 - 8#64)
    (hborn : ∀ r ∈ A.born, r ≠ 8 → r ≠ 9 → ∀ b n, (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i))
    {r : Nat} {b : BitVec 64} {n : Nat} (hbr : (A.envAt k g st.data).regions[r]? = some (b, n))
    {i : Nat} (hi : i < n) : ¬scratch d1 Sr (b + BitVec.ofNat 64 i) := by
  intro hx
  have hb := hA.p.1
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  have h8 : (g 24 - 8#64).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  by_cases hrb : r ∈ A.born
  · by_cases hr89 : r = 8 ∨ r = 9
    · have hnw := hA.wf.noWrap r b n hbr
      have hbn : (b, n) = (g 24, 3072) ∨ (b, n) = (g 24 - 8#64, 8) := by
        rcases hr89 with rfl | rfl
        · exact .inl (Option.some.inj ((hAs.region g (by omega)).symm.trans hbr)).symm
        · refine .inr ((Option.some.inj ((hAs.region g (by omega)).symm.trans hbr)).symm.trans ?_)
          show (g 25, 8) = _
          rw [hb.ret]
      have hlo : (g 24).toNat - 8 ≤ (b + BitVec.ofNat 64 i).toNat := by
        replace hnw : b.toNat + n ≤ 2 ^ 64 := hnw
        rw [toNat_add_ofNat _ _ (by omega)]
        rcases hbn with e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e <;> (try rw [h8]) <;> omega
      unfold scratch at hx
      rw [hr, inRange_iff (by rw [toNat_sub_ofNat (by rw [h8]; omega)]; omega),
        toNat_sub_ofNat (by rw [h8]; omega), h8] at hx
      omega
    · exact hborn r hrb (fun h => hr89 (.inl h)) (fun h => hr89 (.inr h)) b n hbr i hi
        (callee_stack hpre hSr hb.loc hr (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))).1
  · exact hA.outer r b n hbr hrb i hi (callee_out hpre hSr hb.loc hr hx)

/-- **`malloc(16 n)` for tree `t`'s clone**, `n` its `ones`' length, nonempty, from a cut with base
regions only: its block (ghost `blkG t`, RAX) null, or a live block the runtime handed out during the
call, at `B` (the clone's `pmC`); `PE` at the leaf with `t` clones done. -/
theorem malloc_step (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) {A B : Cut2} (hAs : Std A) (hBs : Std B)
    (hAd : A.dirty.tail = []) (hAn : A.rs.length ≤ 24) (hAborn : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 24 ≤ r)
    (hBn : B.rs.length ≤ 24) (hBa : B.aliases.tail = []) (hBb : B.bounds.drop 17 = [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (t : Fin 3) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [(.rax, blkG t)] [] A B 24 Sy [(8, 0, 3072), (9, 0, 8)] [] [] = true)
    (hkeys : KeepsBase σ = true) (hpe : PE rt σ0 m0 a t.val (gOf σ (A.envAt k g st.data)) st1.data)
    (hne : (a.leaves t).ones ≠ []) (hrdi : (reg st1.data .rdi).toNat = 16 * (a.leaves t).ones.length) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PPm rt σ0 m0 a t g d) g' st2) st1 := by
  have hb := hA.p.1
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  let env := A.envAt k g st.data
  obtain ⟨σ', hrt1, hps1, hl0, hc1⟩ := hpe.rt
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := rsp_call hAs hm hrsp
  have h8 : (g 24 - 8#64).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  have hkey : (exOf [(.rax, blkG t)] []).all keyOk = true := by fin_cases t <;> decide
  /- the cut's regions: apart from the call's footprint -/
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      ∀ i < n, ¬RtFoot σ' Sr st1.data (b + BitVec.ofNat 64 i) := by
    intro r b n hbr i hi hx
    have hr24 : r < 24 := by
      have := (List.getElem?_eq_some_iff.mp hbr).1
      simp only [env, Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, List.length_map] at this
      omega
    obtain ⟨hmap, hown⟩ := Std.old hpre hS hAs hAborn hA hr24 hbr hi
    rcases hx with hx | hx | hx
    · rcases hrt1.2.2 _ hx with h | h
      · exact hown h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmap
        cases hmap
    · exact callee_apart hpre hSr hAs hA hr (fun r hrb h8 h9 => by
        rcases hAborn r hrb with h | h | h
        · exact absurd h h8
        · exact absurd h h9
        · intro b n hbr
          have := (List.getElem?_eq_some_iff.mp hbr).1
          simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, List.length_map] at this
          omega) hbr hi hx
    · have := hk0 _ hmap
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
  refine Eventually.mono (pcall hpre hS hAs hBs hA hm hpc (hmal σ')
    ⟨callee_rtPre hpre hSr hb.loc hr hk0 hrt1, hm.df.trans hb.df⟩
    (σ := σ) (res := [(.rax, blkG t)]) (p := 24) (lim := [(8, 0, 3072), (9, 0, 8)]) (clim := [])
    hok hkeys hkey
    (fun q hq => by
      simp only [hAd, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact .inl rfl)
    (Rc := RtFoot σ' Sr st1.data) (Q' := PPm rt σ0 m0 a t) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ'', hal⟩, hdf2⟩
  obtain ⟨hce, hrt2⟩ := rt_callEff hpre hSr hA hm hr hrt1 hal.1 (clim := []) (fun _ h => h.elim)
    (fun _ h => h.elim) hap (B := B) (p := 24)
    (g' := gC σ [(.rax, blkG t)] [] env st2.data)
  have hpost := hal.1
  have unm1 : ∀ x, (st1.data.dmem.get? x).isNone → Unm m0 x := fun x h => by
    unfold Unm
    cases h0 : m0.dmem.get? x
    · rfl
    · have := hk0 x (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  /- the ghosts after the call: σ's but the block's -/
  have hgC : ∀ j, j ≠ blkG t → gC σ [(.rax, blkG t)] [] env st2.data j = gOf σ env j :=
    fun j hj => by simp [gC, gOf, show (blkG t == j) = false from by simpa using Ne.symm hj]
  have hgB : gC σ [(.rax, blkG t)] [] env st2.data (blkG t) = reg st2.data .rax := by simp [gC]
  have hbt : ∀ j, 26 ≤ j → j < 28 ∨ 420 ≤ j → j ≠ blkG t := fun j h1 h2 => by
    fin_cases t <;> simp [blkG] <;> omega
  /- the call misses the arguments' and the round constants' data memory -/
  have hmiss : ∀ x, InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x →
      (st1.data.dmem.get? x).isSome → ¬(σ'.own x ∨ scratch st1.data Sr x ∨ False ∨ (st1.data.dmem.get? x).isNone) :=
    fun x hx hsome h => by
      rcases h with h | h | h | h
      · rcases hrt1.2.2 x h with h | h
        · exact regionsRc_not_own hpre hx h
        · have := regionsRc_mapped hpre hx
          unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      · exact regionsRc_not_stack hpre hx (callee_stack hpre hSr hb.loc hr
          (show scratchRet st1.data Sr x from Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1
      · exact h.elim
      · rw [Option.isNone_iff_eq_none.mp h] at hsome; cases hsome
  /- the clones' blocks: neither the runtime's nor the callee's stack -/
  have hcR : ∀ x, (σ0.own x ∨ Unm m0 x) → ¬σ'.own x → (st1.data.dmem.get? x).isSome →
      ¬(σ'.own x ∨ scratch st1.data Sr x ∨ False ∨ (st1.data.dmem.get? x).isNone) := fun x hx hno hsome h => by
    rcases h with h | h | h | h
    · exact hno h
    · exact new_not_stack hpre hx (callee_stack hpre hSr hb.loc hr
        (show scratchRet st1.data Sr x from Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).1
    · exact h.elim
    · rw [Option.isNone_iff_eq_none.mp h] at hsome; cases hsome
  have hlv2 : LeavesIn a m0 st2.data.dmem :=
    hpe.leaves.keep hpre hpost.2.2.2.1 fun x ⟨r, hr, hx⟩ => hmiss x ⟨r, List.mem_append_left _ hr, hx⟩
  have hkl : ∀ b ∈ σ'.live, b ∈ σ''.live := by
    intro b hb
    rcases hal.2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb]
  have hones := hpe.ones
  refine ⟨hce, fresh2_none hBn, (fun q hq => by rw [hBa] at hq; cases hq),
    (fun q hq => by rw [hBb] at hq; cases hq), hdf2, ?_⟩
  refine ⟨Base.next (fun j hj => gC_base hkeys hkey hj) hb hdf2, ⟨fun t' => ?_, ?_⟩, hlv2, ?_, hne, σ'', hrt2,
    psPre_keep hps1 hkl hpost.1.2 hpost.2.2.2.1 hmiss, fun b h => hkl b (hl0 b h), fun t' ht' => ?_, ?_⟩
  · rw [hgC _ (hbt _ (by omega) (.inr (by omega))), hgC _ (hbt _ (by omega) (.inr (by omega)))]
    exact hones.1 t'
  · rw [hgC _ (hbt _ (by omega) (.inr (by omega)))]; exact hones.2
  · rw [hgC _ (hbt _ (by omega) (.inl (by omega)))]; exact hpe.D
  · have hne' : blkG t' ≠ blkG t := by
      have : t' ≠ t := fun h => by rw [h] at ht'; omega
      fin_cases t <;> fin_cases t' <;> simp_all [blkG]
    rw [hgC _ hne']
    exact (hc1 t' ht').keep hpost.1.2 hpost.2.2.2.1 hcR hkl hrt2.2.1.1.1
  · rw [hgB]
    rcases hal.2 with ⟨h0, -⟩ | ⟨-, hH, -, hl⟩
    · exact .inl h0
    · rw [hrdi] at hH hl
      refine .inr ⟨by rw [hl]; exact List.mem_cons_self .., hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
      rcases (hH.2.2 i hi).1 with h | h | h
      · exact hrt1.2.2 _ h
      · exact .inr (unm1 _ h)
      · exact h.elim

/-- **`f → j0`**, the first `ones` empty: its block the dangling `8`. -/
theorem f_j0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) f (PF rt σ0 m0 a) g st)
    (hm : Match (f.envAt k g st.data) wkF.S3 st'.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 0) (onesLen 0)) (.lit 0)).eval (f.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + j0.i)) :
    ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j0 (PE rt σ0 m0 a 1) g' st' := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PF rt σ0 m0 a g d) fun h => ⟨h.base, h⟩
  have hpe := pe_f hpre hS hA hm (writes_of_edge okFJ0) (fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq; rfl) (rest := [(28, .lit 8)]) (by decide)
  have h0 : (a.leaves 0).ones = [] := by
    have hz := (LayoutTables.zero_test (onesLen 0) hc).mp rfl
    have hlen := (hpe.ones.1 0).1
    have e : gOf (σL ++ [(26, dS), (28, .lit 8)]) (f.envAt k g st.data) 420 = (onesLen 0).eval (f.envAt k g st.data) := rfl
    rw [show (420 + (0 : Fin 3).val) = 420 from rfl, e, hz] at hlen
    exact List.length_eq_zero_iff.mp (by rw [← hlen]; rfl)
  exact ⟨_, skip_step hpre hS f_std cut2_std rfl (by decide) rfl (by decide) hA' hm hpc okFJ0 (by decide)
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; rfl) 0 hpe rfl h0⟩

/-- **`f → c0.pmC`**, the first `ones` nonempty: `malloc(16 n)`, its block null or handed out. -/
theorem f_pm0 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) f (PF rt σ0 m0 a) g st)
    (hm : Match (f.envAt k g st.data) wkF.S4 st1.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 0) (onesLen 0)) (.lit 0)).eval (f.envAt k g st.data) = false)
    (hpc : Stop.Ok (f.envAt k g st.data) k st1 (.call "malloc" c0.pmC.i)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c0.pmC
      (fun g d => Base m0 g d ∧ PPm rt σ0 m0 a 0 g d) g' st2) st1 := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PF rt σ0 m0 a g d) fun h => ⟨h.base, h⟩
  let env := f.envAt k g st.data
  have hpe := pe_f hpre hS hA hm (writes_of_call okFPm0) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl)
    (rest := []) (by decide)
  have hlen := (hpe.ones.1 0).1
  have e : gOf (σL ++ [(26, dS)]) env 420 = (onesLen 0).eval env := rfl
  rw [show (420 + (0 : Fin 3).val) = 420 from rfl, e] at hlen
  have hne : (a.leaves 0).ones ≠ [] := by
    intro h0
    have hz : (onesLen 0).eval env ≠ 0 := fun h => by
      have := (LayoutTables.zero_test (onesLen 0) hc).mpr h
      cases this
    rw [h0] at hlen
    exact hz (BitVec.eq_of_toNat_eq (by rw [hlen]; rfl))
  exact malloc_step hpre hS hSr hmal f_std cut2_std rfl (by decide) (by decide) (by decide) rfl (by decide) hA' hm
    hpc wkF_S4_rsp 0 okFPm0 (by decide) hpe hne (rdi_shl4 hm wkF_S4_rdi hlen (ones_lt hpe.leaves 0))


/-- Tree `t`'s `ones` empty, by the code's test of its length. -/
theorem ones_nil {env : Env} {g : Nat → BitVec 64} (hones : OnesG a g) (t : Fin 3)
    (he : g (420 + t.val) = (onesLen t.val).eval env)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen t.val) (onesLen t.val)) (.lit 0)).eval env = true) :
    (a.leaves t).ones = [] := by
  have hz := (LayoutTables.zero_test (onesLen t.val) hc).mp rfl
  have hlen := (hones.1 t).1
  rw [he, hz] at hlen
  exact List.length_eq_zero_iff.mp (by rw [← hlen]; rfl)

/-- Tree `t`'s `ones` nonempty, by the code's test of its length. -/
theorem ones_ne {env : Env} {g : Nat → BitVec 64} (hones : OnesG a g) (t : Fin 3)
    (he : g (420 + t.val) = (onesLen t.val).eval env)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen t.val) (onesLen t.val)) (.lit 0)).eval env = false) :
    (a.leaves t).ones ≠ [] := by
  intro h0
  have hz : (onesLen t.val).eval env ≠ 0 := fun h => by
    have := (LayoutTables.zero_test (onesLen t.val) hc).mpr h
    cases this
  have hlen := (hones.1 t).1
  rw [he, h0] at hlen
  exact hz (BitVec.eq_of_toNat_eq (by rw [hlen]; rfl))

/-- **`j0 → j1`**, the second `ones` empty: its block the dangling `8`. -/
theorem j0_j1 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j0 (PE rt σ0 m0 a 1) g st)
    (hm : Match (j0.envAt k g st.data) wkJ0.S0 st'.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 1) (onesLen 1)) (.lit 0)).eval (j0.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + j1.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j1 (PE rt σ0 m0 a 2)
      (gOf [(421, onesLen 1), (38, .lit 8)] (j0.envAt k g st.data)) st' := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PE rt σ0 m0 a 1 g d) fun h => ⟨h.base, h⟩
  have hlim : ∀ q ∈ [((8 : Nat), (0 : Nat), (3072 : Nat))], StackLim q = true := by decide
  have hpe := pe_j hpre hS cut2_std hA hm (σ := [(421, onesLen 1), (38, .lit 8)]) (writes_of_edge okJ0J1) hlim (by decide) (by decide) rfl
    (fun t ht => by obtain rfl : t = 0 := Fin.ext (by omega); rfl)
  exact skip_step hpre hS cut2_std cut2_std rfl (by decide) rfl (by decide) hA' hm hpc okJ0J1 (by decide) hlim 1
    hpe rfl (ones_nil hpe.ones 1 rfl hc)

/-- **`j0 → c1.pmC`**, the second `ones` nonempty: `malloc(16 n)`, its block null or handed out. -/
theorem j0_pm1 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j0 (PE rt σ0 m0 a 1) g st)
    (hm : Match (j0.envAt k g st.data) wkJ0.S1 st1.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 1) (onesLen 1)) (.lit 0)).eval (j0.envAt k g st.data) = false)
    (hpc : Stop.Ok (j0.envAt k g st.data) k st1 (.call "malloc" c1.pmC.i)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c1.pmC
      (fun g d => Base m0 g d ∧ PPm rt σ0 m0 a 1 g d) g' st2) st1 := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PE rt σ0 m0 a 1 g d) fun h => ⟨h.base, h⟩
  have hpe := pe_j hpre hS cut2_std hA hm (σ := [(421, onesLen 1), (425, onesPtr 1)]) (writes_of_call okJ0Pm1) (by decide) (by decide) (by decide) rfl
    (fun t ht => by obtain rfl : t = 0 := Fin.ext (by omega); rfl)
  exact malloc_step hpre hS hSr hmal cut2_std cut2_std rfl (by decide) (by decide) (by decide) rfl (by decide) hA'
    hm hpc wkJ0_S1_rsp 1 okJ0Pm1 (by decide) hpe (ones_ne hpe.ones 1 rfl hc)
    (rdi_shl4 hm wkJ0_S1_rdi (hpe.ones.1 1).1 (ones_lt hpe.leaves 1))

/-- **`j1 → j2`**, the third `ones` empty: its block the dangling `8`. -/
theorem j1_j2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j1 (PE rt σ0 m0 a 2) g st)
    (hm : Match (j1.envAt k g st.data) wkJ1.S0 st'.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 2) (onesLen 2)) (.lit 0)).eval (j1.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + j2.i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j2 (PE rt σ0 m0 a 3)
      (gOf [(422, onesLen 2), (39, .lit 8)] (j1.envAt k g st.data)) st' := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PE rt σ0 m0 a 2 g d) fun h => ⟨h.base, h⟩
  have hlim : ∀ q ∈ [((8 : Nat), (0 : Nat), (3072 : Nat))], StackLim q = true := by decide
  have hpe := pe_j hpre hS cut2_std hA hm (σ := [(422, onesLen 2), (39, .lit 8)]) (writes_of_edge okJ1J2) hlim (by decide) (by decide) rfl
    (fun t ht => by fin_cases t <;> first | rfl | exact absurd ht (by decide))
  exact skip_step hpre hS cut2_std cut2_std rfl (by decide) rfl (by decide) hA' hm hpc okJ1J2 (by decide) hlim 2
    hpe rfl (ones_nil hpe.ones 2 rfl hc)

/-- **`j1 → c2.pmC`**, the third `ones` nonempty: `malloc(16 n)`, its block null or handed out. -/
theorem j1_pm2 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) j1 (PE rt σ0 m0 a 2) g st)
    (hm : Match (j1.envAt k g st.data) wkJ1.S1 st1.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (onesLen 2) (onesLen 2)) (.lit 0)).eval (j1.envAt k g st.data) = false)
    (hpc : Stop.Ok (j1.envAt k g st.data) k st1 (.call "malloc" c2.pmC.i)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c2.pmC
      (fun g d => Base m0 g d ∧ PPm rt σ0 m0 a 2 g d) g' st2) st1 := by
  have hA' := hA.mapP (P' := fun g d => Base m0 g d ∧ PE rt σ0 m0 a 2 g d) fun h => ⟨h.base, h⟩
  have hpe := pe_j hpre hS cut2_std hA hm (σ := [(422, onesLen 2), (426, onesPtr 2)]) (writes_of_call okJ1Pm2) (by decide) (by decide) (by decide) rfl
    (fun t _ => by fin_cases t <;> rfl)
  exact malloc_step hpre hS hSr hmal cut2_std cut2_std rfl (by decide) (by decide) (by decide) rfl (by decide) hA'
    hm hpc wkJ1_S1_rsp 2 okJ1Pm2 (by decide) hpe (ones_ne hpe.ones 2 rfl hc)
    (rdi_shl4 hm wkJ1_S1_rdi (hpe.ones.1 2).1 (ones_lt hpe.leaves 2))

end

end

end ProverAsm.Bus.X64.Products.E
