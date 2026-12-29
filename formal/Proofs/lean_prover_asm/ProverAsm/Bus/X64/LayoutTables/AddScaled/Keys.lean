module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search

/-!
# `Form::add_scaled`: the scan of a node's keys

At key `i` of the node (`sk i`) and at word `j` of it (`sw i`), the walk's tests are the scan's:
the keys' end (`cEnd`), the leaf (`cLeaf`), the shorter length zero (`cMin0`), a word's or a
length's order (`selEq`, `selLe`, `Scan`). Their values (`cEnd_eval`, `cLeaf_eval`, `cMin0_eval`)
and the scan's stop (`findKey_at`, `findKey_end`) give each leaf's cut: the leaf edge (`out_vac`),
down an edge (`out_sd`), found (`out_fd`), the next key (`out_sk`), its words (`out_sw`, `out_sww`).
`sk_gen` and `sw_gen` are the two cuts' steps, for any key index; `KeysSteps` has their walks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)

set_option Elab.async false

@[expose] public section

/-! ## The tests -/

/-- `rdx` at the keys' end. -/
def cEnd (i : Nat) : SBool := .cmp .eq .W64 (.ptr 6 (8 + 24 * i)) (.var 41)

/-- No height left: a leaf. -/
def cLeaf : SBool := .cmp .ult .W64 (.var 31) (.lit 1)

/-- Key `i`'s length. -/
def klS (i : Nat) : Sym := .load 6 (24 + 24 * i) 8

/-- Key `i`'s buffer. -/
def kpS (i : Nat) : Sym := .load 6 (16 + 24 * i) 8

/-- The shorter of key `i`'s length and the key's. -/
def minS (i : Nat) : Sym := .ite (.cmp .ult .W64 (klS i) (.var 29)) (klS i) (.var 29)

/-- The shorter length is zero. -/
def cMin0 (i : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (minS i) (minS i)) (.lit 0)

/-- The words differ. -/
def cWne : SBool := .not (.cmp .eq .W64 (.load 8 0 8) (.load 7 0 8))

/-- Words left after this one. -/
def cMore : SBool := .not (.cmp .eq .W64 (.var 45) (.bin .add .W64 (.var 44) (.lit 1)))

/-- The ghosts at the leaf edge `e`. -/
def σvac (e : Sym) : List (Nat × Sym) := [(30, .ptr 6 0), (49, e), (56, .ptr 6 8)]

/-- The ghosts down edge `e`. -/
def σsdn (e : Sym) : List (Nat × Sym) := [(31, .bin .sub .W64 (.var 31) (.lit 1)), (42, e)]

/-- The ghosts found at key `i`. -/
def σfd (i : Nat) : List (Nat × Sym) := [(30, .ptr 6 0), (49, .lit i)]

/-- The ghosts at key `i`'s first word. -/
def σsw (i : Nat) : List (Nat × Sym) :=
  [(43, kpS i), (44, .lit 0), (45, minS i), (46, klS i), (47, kpS i), (48, .var 28)]

/-- The ghosts at the next word. -/
def σsww : List (Nat × Sym) :=
  [(44, .bin .add .W64 (.var 44) (.lit 1)),
    (47, .bin .add .W64 (.var 43) (.bin .mul .W64 (.bin .add .W64 (.var 44) (.lit 1)) (.lit 8))),
    (48, .bin .add .W64 (.var 28) (.bin .mul .W64 (.bin .add .W64 (.var 44) (.lit 1)) (.lit 8)))]

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

theorem ofNat_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- `8 j` past an address, as the code's `x + 8 j`. -/
theorem off_mul8 (b x : BitVec 64) : off b (8 * x.toNat) = b + BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) := by
  rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mul_comm]

section
variable [Kraken.Labels] {env : Env}

/-- **The keys' end**: key `i` is the end exactly when `i` is the node's length. -/
theorem cEnd_eval {a : BitVec 64} {i L : Nat} (hi : i ≤ 11) (hL : L ≤ 11) (hb : env.base 6 = a)
    (h41 : env.vars 41 = off a (8 + 24 * L)) : (cEnd i).eval env = decide (i = L) := by
  show CmpOp.apply .eq .W64 (env.base 6 + BitVec.ofInt 64 ↑(8 + 24 * i)) (env.vars 41) = _
  rw [hb, h41, CmpOp.apply, Sym.low_W64, Sym.low_W64, off, show BitVec.ofInt 64 ↑(8 + 24 * i) =
    BitVec.ofNat 64 (8 + 24 * i) from BitVec.ofInt_natCast _ _]
  by_cases h : i = L
  · subst h; simp
  · have : BitVec.ofNat 64 (8 + 24 * i) ≠ BitVec.ofNat 64 (8 + 24 * L) := fun e =>
      h (by have := (ofNat_inj (by omega) (by omega)).mp e; omega)
    simp [h, this]

/-- **A leaf**: no height left. -/
theorem cLeaf_eval : cLeaf.eval env = decide ((env.vars 31).toNat = 0) := by
  show CmpOp.apply .ult .W64 (env.vars 31) (BitVec.ofNat 64 1) = _
  simp only [CmpOp.apply, Sym.low_W64, BitVec.ult, BitVec.toNat_ofNat]
  simp

/-- **The shorter length**. -/
theorem minS_eval {i a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hk : (klS i).eval env = BitVec.ofNat 64 a)
    (h29 : (env.vars 29).toNat = b) : (minS i).eval env = BitVec.ofNat 64 (min a b) := by
  have e29 : env.vars 29 = BitVec.ofNat 64 b := by rw [← h29, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show (if CmpOp.apply .ult .W64 ((klS i).eval env) (env.vars 29) then (klS i).eval env else env.vars 29) = _
  rw [hk, e29, CmpOp.apply, Sym.low_W64, Sym.low_W64, ofNat_ult ha hb]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left h.le]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rw [Nat.min_eq_right (by omega)]

theorem cMin0_eval {i a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hk : (klS i).eval env = BitVec.ofNat 64 a)
    (h29 : (env.vars 29).toNat = b) : (cMin0 i).eval env = decide (min a b = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((minS i).eval env) ((minS i).eval env)) (BitVec.ofNat 64 0) = _
  rw [and64, eq64, minS_eval ha hb hk h29]
  by_cases h : min a b = 0
  · simp [h]
  · have : BitVec.ofNat 64 (min a b) ≠ BitVec.ofNat 64 0 := fun e =>
      h ((ofNat_inj (by omega) (by decide)).mp e)
    simp [h, this]

/-- **Two values' order** by the walk's two tests. -/
theorem sel_cmp {w x y : Sym} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) :
    (selEq w x y).eval env = decide (a = b) ∧ (selLe w x y).eval env = decide (a ≤ b) := by
  rw [selEq_eval, selLe_eval, hx, hy, ofNat_ult hb ha]
  refine ⟨decide_eq_decide.mpr (ofNat_inj ha hb), ?_⟩
  simp only [Bool.not_eq_eq_eq_not]
  by_cases h : a ≤ b <;> simp [h]; omega

end

/-! ## The scan's stop -/

/-- **The scan stops at key `i`** with order `o`, not above. -/
theorem findKey_at {m : List Nat} {ks : List KV} {i : Nat} (hi : i < ks.length)
    (hlt : ∀ j (hj : j < ks.length), j < i → monoCmp m ks[j].2.1 = .gt) {o : Ordering}
    (ho : monoCmp m ks[i].2.1 = o) (hne : o ≠ .gt) : findKey m ks = (i, o == .eq) := by
  rw [findKey_of_scan m ks i hlt hi.le (fun _ => by rw [ho]; exact hne)]
  simp only [Prod.mk.injEq, true_and]
  cases o <;> simp_all

/-- **The scan at the end**. -/
theorem findKey_end {m : List Nat} {ks : List KV}
    (hlt : ∀ j (hj : j < ks.length), j < ks.length → monoCmp m ks[j].2.1 = .gt) :
    findKey m ks = (ks.length, false) := by
  rw [findKey_of_scan m ks ks.length hlt le_rfl (fun h => absurd h (by omega))]
  simp

/-! ## The leaves' cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st st' : MachineState}

/-- A cut of the scan: region 6 the node (30). -/
def ScanCut (A : Cut2) : Prop := Std0 A = true ∧ A.rs[6]? = some (30, 544)

theorem scanCut_base {A : Cut2} (hA : ScanCut A) {d : MachineData} :
    (A.envAt k g' d).base 6 = g' 30 :=
  Env.base_eq (show (A.regions g')[6]? = some (g' 30, 544) by rw [Cut.regions_get, hA.2]; rfl)

/-- The ghosts `σ` gives, past those it sets, are the cut's. -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    gOf σ env j = env.vars j := by
  rw [gOf, sv_of_not_mem σ h]; rfl

/-- **The leaf edge `e`**: `PVac`. -/
theorem out_vac {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : ScanCut A)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own))
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path} {nd : Node}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd 0 g' st.data)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + vac.i))
    (hw : writesWithin Sy [] = true) {e : Sym} (hok : edgeOk2 (σvac e) A vac 6 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered (σvac e) [] A vac) = true)
    (he : findKey m nd.keys = ((e.eval (A.envAt k g' st.data)).toNat, false))
    (h40 : (g' 40).toNat = nd.keys.length) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) vac (PVac rt σ0 m0 f g tf tg)
      (gOf (σvac e) (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hb := scanCut_base (k := k) (g' := g') hAc (d := st.data)
  have h30 : gOf (σvac e) (A.envAt k g' st.data) 30 = g' 30 := by
    show (A.envAt k g' st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [hb]; exact BitVec.add_zero _
  refine next_as hA hm hpc hok hcov (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) ⟨t, h, kk, kb, m, c, T, H, ctx, nd, ?_, he, ?_, ?_⟩
  · refine search_congr hs (by rw [hmem]; rfl) (df_leaf hm) fun j h1 h2 => ?_
    by_cases hj : j = 30
    · subst hj; exact h30
    · rw [gOf_keep (by simp [σvac]; omega)]; rfl
  · rw [gOf_keep (by simp [σvac])]; exact h40
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h30⟩ := id hs
    show (A.envAt k g' st.data).base 6 + BitVec.ofInt 64 8 = _
    rw [hb, h30]
    rfl

omit [Host] in
theorem sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat - 1 := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

/-- The search's node and what the scan reads of it. -/
theorem search_node {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat}
    {ctx : Path} {nd : Node} {hl : Nat} {d : MachineData}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd hl g' d) :
    ∃ σ xs, World rt σ0 m0 tf σ (fk f g kk) (some T) xs d ∧ Clone m xs g' d ∧ Around T m ctx nd ∧
      PathShape hl ctx ∧ NodeAt d.dmem hl (ctx.head?.map fun q ↦ (q.1.addr, q.2)) nd ∧ g' 30 = nd.addr := by
  obtain ⟨σ, xs, -, hW, hCl, -, -, hAr, -, hPS, hn, h30⟩ := hs
  exact ⟨σ, xs, hW, hCl, hAr, hPS, hn, h30⟩

/-- **A block of the search's node**: in the world's blocks. -/
theorem node_in_world {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat}
    {ctx : Path} {nd : Node} {hl : Nat} {d : MachineData}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd hl g' d) {b : BitVec 64 × Nat}
    (hb : b ∈ nd.blocks) : b ∈ formBlocks (some T) := by
  obtain ⟨-, -, -, -, hAr, hPS, -⟩ := search_node hs
  show b ∈ T.blocks
  rw [← hAr.1]
  exact blocks_plug ctx nd hPS.ok b hb

/-- **Down edge `e`**: `PSd`, the node a new region of 640 bytes. -/
theorem out_sd (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : ScanCut A)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own))
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path} {nd : Node}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd (g' 31).toNat g' st.data) (hl0 : 0 < (g' 31).toNat)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + sd.i))
    (hw : writesWithin Sy [] = true) {e : Sym} (hok : edgeOk2 (σsdn e) A sd 6 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered (σsdn e) [] A sd) = true)
    (he : findKey m nd.keys = ((e.eval (A.envAt k g' st.data)).toNat, false)) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) sd (PSd rt σ0 m0 f g tf tg)
      (gOf (σsdn e) (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  obtain ⟨σ, xs, hW, -, -, -, hn, h30⟩ := search_node hs
  have hW' := world_frame hW hk (R := fun _ => False) (fun a _ => by rw [hmem]; rfl)
    (fun p _ hn => by rw [hmem]; exact hn) (fun _ h => h.elim)
    (fun _ _ _ _ h => h) (by rw [df_leaf hm]; exact hW.2.1)
  have hg : ∀ j, j ≠ 31 → j ≠ 42 → gOf (σsdn e) (A.envAt k g' st.data) j = g' j := fun j h1 h2 => by
    rw [gOf_keep (by simp [σsdn]; omega)]; rfl
  obtain ⟨a, ks, es⟩ := nd
  have hes : es ≠ [] := by
    rw [NodeAt.eq_def] at hn
    have := (hn.2.2.2.2.2 hl0).1
    intro h; rw [h] at this; simp at this
  have hsz : Node.size es = 640 := by unfold Node.size; simp [hes]
  have hblk : (a, 640) ∈ formBlocks (some T) := by
    rw [← hsz]; exact node_in_world hs node_blocks.1
  have hc : Std0 sd = true := by decide +kernel
  refine next_as hA hm hpc hok hcov ?_ (fun q hq => by cases hq) (fun q hq => ?_) ?_
  · refine fresh_world hpre hS (hA.kept.trans hk) hW' hc (by rw [hg 17 (by decide) (by decide)]; exact base17 hA)
      (by rw [hg 5 (by decide) (by decide)]; exact (base0 hA hAc.1).2.1)
      (fun r hr hro => by have := nro_of_check (ok := [0, 5]) (by decide +kernel) r hr hro; simpa using this)
      fun r hr b sz hb' => ?_
    have hr6 : r = 6 := by have := regions_lt (B := sd.toCut) hb'; have : sd.rs.length = 7 := rfl; omega
    subst hr6
    rw [show (sd.regions _)[6]? = some (gOf (σsdn e) (A.envAt k g' st.data) 30, 640) from rfl,
      hg 30 (by decide) (by decide), h30, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨by decide +kernel, by decide +kernel, by decide, _, List.mem_append_left _ hblk, 0, le_rfl, by simp; rfl⟩
  · -- the bound: the edge at most the node's length
    simp only [sd, mk, List.mem_cons, List.mem_nil_iff, or_false] at hq
    subst hq
    show (gOf (σsdn e) (A.envAt k g' st.data) 42).toNat < 12
    show (e.eval (A.envAt k g' st.data)).toNat < 12
    have h1 := (findKey_spec m ks).1
    have h2 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
    rw [show Node.keys (.mk a ks es) = ks from rfl] at he
    rw [he] at h1
    omega
  · refine ⟨t, h, kk, kb, m, c, T, H, ctx, .mk a ks es, (g' 31).toNat, search_congr hs (by rw [hmem]; rfl)
      (df_leaf hm) fun j h1 h2 => hg j (by omega) (by omega), hl0, ?_, he⟩
    show (BinOp.apply .sub .W64 (g' 31) (BitVec.ofNat 64 1)).toNat + 1 = _
    rw [sub1_toNat hl0]; omega

/-- **Found at key `i`**: `PFd`. -/
theorem out_fd {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : ScanCut A)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own))
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path} {nd : Node}
    {hl : Nat} (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd hl g' st.data)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + fd.i))
    (hw : writesWithin Sy [] = true) {i : Nat} (hi : i < 2 ^ 64) (hok : edgeOk2 (σfd i) A fd 6 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered (σfd i) [] A fd) = true) (he : findKey m nd.keys = (i, true)) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) fd (PFd rt σ0 m0 f g tf tg)
      (gOf (σfd i) (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hb := scanCut_base (k := k) (g' := g') hAc (d := st.data)
  refine next_as hA hm hpc hok hcov (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) ⟨t, h, kk, kb, m, c, T, H, ctx, nd, hl, ?_, ?_⟩
  · refine search_congr hs (by rw [hmem]; rfl) (df_leaf hm) fun j h1 h2 => ?_
    by_cases hj : j = 30
    · subst hj
      show (A.envAt k g' st.data).base 6 + BitVec.ofInt 64 0 = _
      rw [hb]; exact BitVec.add_zero _
    · rw [gOf_keep (by simp [σfd]; omega)]; rfl
  · show findKey m nd.keys = ((BitVec.ofNat 64 i).toNat, true)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]; exact he

/-- **The next key**: `PSk (i + 1)`, key `i` below the entry's. -/
theorem out_sk {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) {i : Nat}
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path} {nd : Node}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx nd (g' 31).toNat g' st.data) (hsc : Scan m nd i g')
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (sk 544 (i + 1)).i))
    (hw : writesWithin Sy [] = true) (hok : edgeOk2 [] A (sk 544 (i + 1)) 7 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered [] [] A (sk 544 (i + 1))) = true)
    (hi : i < nd.keys.length) (hgt : monoCmp m nd.keys[i].2.1 = .gt) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 (i + 1)) (PSk rt σ0 m0 f g tf tg (i + 1))
      (gOf [] (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hg : gOf [] (A.envAt k g' st.data) = g' := funext fun _ => rfl
  refine next_as hA hm hpc hok hcov (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) ?_
  rw [hg]
  obtain ⟨-, h40, h41, hlt⟩ := hsc
  refine ⟨t, h, kk, kb, m, c, T, H, ctx, nd, search_congr hs (by rw [hmem]; rfl) (df_leaf hm) fun _ _ _ => rfl,
    hi, h40, h41, fun j hj hji => ?_⟩
  rcases Nat.lt_or_ge j i with hj' | hj'
  · exact hlt j hj hj'
  · obtain rfl : j = i := by omega
    exact hgt

omit [Host] in
/-- The clone's block, the world's spare one, when the key has words. -/
theorem clone_blk {m : List Nat} {xs : List (BitVec 64 × Nat)} {d : MachineData} (hCl : Clone m xs g' d)
    (hm : m.length ≠ 0) : (g' 28, 8 * m.length) ∈ xs := by
  rw [hCl.2.2.1]; simp [Buf.block, hm]

/-- **A word of the key and of key `i`**, `j` below the shorter length: regions 7 and 8 at a cut whose
ghosts 47, 48 are their addresses, `8 j` into key `i`'s buffer and the clone, are new at the edge. -/
theorem fresh_words (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {B : Cut2} (hc : Std0 B = true)
    (hB7 : B.rs[7]? = some (47, 8)) (hB8 : B.rs[8]? = some (48, 8)) (hBl : B.rs.length = 9)
    (hro : B.ro.contains 7 && B.ro.contains 8 && B.born.contains 7 && B.born.contains 8 = true)
    (hnro : (List.range B.rs.length).all (fun r => B.ro.contains r || [0, 5].contains r) = true)
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path}
    {a : BitVec 64} {ks : List KV} {es : List Node} {hl : Nat} {d : MachineData}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx (.mk a ks es) hl g' d)
        (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {i : Nat} (hi : i < ks.length) {j : Nat} (hj : j < min m.length ks[i].2.1.length) {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (h47 : gB 47 = off ks[i].1.ptr (8 * j)) (h48 : gB 48 = off (g' 28) (8 * j)) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 7 := by
  obtain ⟨σ, xs, hW, hCl, -, -, hn, -⟩ := search_node hs
  have hle : ks[i].2.1.length ≤ ks[i].1.cap := by
    rw [NodeAt.eq_def] at hn; exact (hn.2.2.2.1 i hi).1.1.2.2.2.1
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hro
  obtain ⟨⟨⟨h7, h8⟩, b7⟩, b8⟩ := hro
  refine fresh_world hpre hS hk0 hW hc h17 h5
    (fun r hr hro => by have := nro_of_check (ok := [0, 5]) hnro r hr hro; simpa using this) fun r hr b sz hb => ?_
  have hr' : r < 9 := by have := regions_lt (B := B.toCut) hb; omega
  rw [Cut.regions_get] at hb
  rcases (show r = 7 ∨ r = 8 by omega) with rfl | rfl
  · rw [hB7, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨h7, b7, by decide, _, List.mem_append_left _ (node_in_world hs (node_blocks.2 i hi (by omega))),
      8 * j, by omega, h47⟩
  · rw [hB8, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h8, b8, by decide, _, List.mem_append_right _ (clone_blk hCl (by omega)), 8 * j, by omega, h48⟩

/-- The words' aliases at `sw`: ghosts 47 and 48 are `43 + 8 · 44` and `28 + 8 · 44`. -/
theorem sw_aliases {i : Nat} {gB : Nat → BitVec 64} {d : MachineData}
    (h47 : gB 47 = gB 43 + BinOp.apply .mul .W64 (gB 44) (BitVec.ofNat 64 8))
    (h48 : gB 48 = gB 28 + BinOp.apply .mul .W64 (gB 44) (BitVec.ofNat 64 8)) :
    ∀ q ∈ (sw 544 i).aliases, q.1.eval ((sw 544 i).envAt k gB d) =
      ((sw 544 i).envAt k gB d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [sw, mk, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · rw [eval_mkAdd64, eval_mkBin,
      Env.base_eq (show ((sw 544 i).regions gB)[7]? = some (gB 47, 8) from rfl), h47]
    exact (BitVec.add_zero _).symm
  · rw [eval_mkAdd64, eval_mkBin,
      Env.base_eq (show ((sw 544 i).regions gB)[8]? = some (gB 48, 8) from rfl), h48]
    exact (BitVec.add_zero _).symm

/-- **Key `i`'s words**: `PSw i` at its first word. -/
theorem out_sw (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {i : Nat}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 i) (PSk rt σ0 m0 f g tf tg i) g' st
        (rtRel σ0.own))
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path}
    {a : BitVec 64} {ks : List KV} {es : List Node}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx (.mk a ks es) (g' 31).toNat g' st.data)
    (hsc : Scan m (.mk a ks es) i g')
    {Sy : SState} (hm : Match ((sk 544 i).envAt k g' st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (sw 544 i).i)) (hw : writesWithin Sy [] = true)
    (hok : edgeOk2 (σsw i) (sk 544 i) (sw 544 i) 7 Sy [] = true)
    (hcov : ((sk 544 i).dirty ++ []).all (covered (σsw i) [] (sk 544 i) (sw 544 i)) = true)
    (hi : i < ks.length) (hmin : 0 < min m.length ks[i].2.1.length) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 i) (PSw rt σ0 m0 f g tf tg i)
      (gOf (σsw i) ((sk 544 i).envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  have hc : Std0 (sk 544 i) = true := rfl
  obtain ⟨σ, xs, hW, hCl, -, -, hn, h30⟩ := search_node hs
  have hb : ((sk 544 i).envAt k g' st.data).base 6 = a := by
    rw [scanCut_base (A := sk 544 i) ⟨hc, rfl⟩]; exact h30
  obtain ⟨hkp, hkl, hle, h63, -, -⟩ := node_key hn hb rfl hi
  have h29 : (g' 29).toNat = m.length := hCl.1
  have hmin' := minS_eval (env := (sk 544 i).envAt k g' st.data) (i := i) (by omega) (by omega) hkl h29
  set env := (sk 544 i).envAt k g' st.data
  have hg : ∀ j, (j < 43 ∨ 48 < j) → gOf (σsw i) env j = g' j := fun j hj => by
    rw [gOf_keep (by simp [σsw]; omega)]; rfl
  have g43 : gOf (σsw i) env 43 = ks[i].1.ptr := hkp
  have g44 : gOf (σsw i) env 44 = BitVec.ofNat 64 0 := rfl
  have g45 : gOf (σsw i) env 45 = BitVec.ofNat 64 (min ks[i].2.1.length m.length) := hmin'
  have g46 : gOf (σsw i) env 46 = BitVec.ofNat 64 ks[i].2.1.length := hkl
  have g47 : gOf (σsw i) env 47 = ks[i].1.ptr := hkp
  have g48 : gOf (σsw i) env 48 = g' 28 := rfl
  have hc' : Std0 (sw 544 i) = true := rfl
  have hs' := search_congr hs (by rw [hmem]; rfl) (df_leaf hm) (fun _ _ _ => rfl)
  refine next_as hA hm hpc hok hcov ?_ (sw_aliases (by rw [g47, g43, g44]; simp [BinOp.apply])
      (by rw [g48, hg 28 (by omega), g44]; simp [BinOp.apply]))
    (fun q hq => by simp [sw, mk] at hq) ?_
  · refine fresh_words hpre hS hc' rfl rfl rfl rfl rfl hs' (hA.kept.trans hk) hi
      (j := 0) (gB := gOf (σsw i) env) (by omega) (by rw [hg 17 (by omega)]; exact base17 hA)
      (by rw [hg 5 (by omega)]; exact (base0 hA hc).2.1) (by rw [g47]; simp [off]) (by rw [g48]; simp [off])
  · obtain ⟨hi', h40, h41, hlt⟩ := hsc
    refine ⟨t, h, kk, kb, m, c, T, H, ctx, .mk a ks es, ?_, ⟨hi', ?_, ?_, hlt⟩, hi, g43, ?_, ?_, ?_, by rw [g44]; rfl⟩
    · rw [hg 31 (by omega)]
      exact search_congr hs (by rw [hmem]; rfl) (df_leaf hm) fun j h1 h2 => hg j (by omega)
    · rw [hg 40 (by omega)]; exact h40
    · rw [hg 41 (by omega)]; exact h41
    · rw [g46, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    · rw [g45, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.min_comm]; rfl
    · rw [g44, g45, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      show 0 % 2 ^ 64 < _
      have : min ks[i].2.1.length m.length < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this]; omega

omit [Host] in
theorem add1_eq (x : BitVec 64) : BinOp.apply .add .W64 x (BitVec.ofNat 64 1) = x + 1 := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]; rfl

omit [Host] in
theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]

/-- **Key `i`'s next word**: `PSw i` at word `j + 1`, the words before it equal. -/
theorem out_sww (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {i : Nat}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 i) (PSw rt σ0 m0 f g tf tg i) g' st
        (rtRel σ0.own))
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {ctx : Path}
    {a : BitVec 64} {ks : List KV} {es : List Node}
    (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H ctx (.mk a ks es) (g' 31).toNat g' st.data)
    (hsc : Scan m (.mk a ks es) i g') (hi : i < ks.length) (h43 : g' 43 = ks[i].1.ptr)
    (h46 : (g' 46).toNat = ks[i].2.1.length) (h45 : (g' 45).toNat = min m.length ks[i].2.1.length)
    (htake : m.take ((g' 44).toNat + 1) = ks[i].2.1.take ((g' 44).toNat + 1))
    (hj1 : (g' 44).toNat + 1 < (g' 45).toNat)
    {Sy : SState} (hm : Match ((sw 544 i).envAt k g' st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (sw 544 i).i)) (hw : writesWithin Sy [] = true)
    (hok : edgeOk2 σsww (sw 544 i) (sw 544 i) 7 Sy [] = true)
    (hcov : ((sw 544 i).dirty ++ []).all (covered σsww [] (sw 544 i) (sw 544 i)) = true) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 i) (PSw rt σ0 m0 f g tf tg i)
      (gOf σsww ((sw 544 i).envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  have hc : Std0 (sw 544 i) = true := rfl
  have hs' := search_congr hs (by rw [hmem]; rfl) (df_leaf hm) (fun _ _ _ => rfl)
  set env := (sw 544 i).envAt k g' st.data
  have hg : ∀ j, j ≠ 44 → j ≠ 47 → j ≠ 48 → gOf σsww env j = g' j := fun j h1 h2 h3 => by
    rw [gOf_keep (by simp [σsww]; omega)]; rfl
  have g44 : gOf σsww env 44 = g' 44 + 1 := add1_eq _
  have hj64 : (g' 44).toNat + 1 < 2 ^ 64 := by have := (g' 45).isLt; omega
  have g44n : (gOf σsww env 44).toNat = (g' 44).toNat + 1 := by
    rw [g44, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hj64]
  have g47 : gOf σsww env 47 = g' 43 + BinOp.apply .mul .W64 (gOf σsww env 44) (BitVec.ofNat 64 8) := by
    show BinOp.apply .add .W64 (g' 43) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 44) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 8)) = _
    rw [add_eq]; rfl
  have g48 : gOf σsww env 48 = g' 28 + BinOp.apply .mul .W64 (gOf σsww env 44) (BitVec.ofNat 64 8) := by
    show BinOp.apply .add .W64 (g' 28) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 44) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 8)) = _
    rw [add_eq]; rfl
  refine next_as hA hm hpc hok hcov ?_ (sw_aliases (by rw [g47, hg 43 (by decide) (by decide) (by decide)])
      (by rw [g48, hg 28 (by decide) (by decide) (by decide)]))
    (fun q hq => by simp [sw, mk] at hq) ?_
  · refine fresh_words hpre hS hc rfl rfl rfl rfl rfl hs' (hA.kept.trans hk) hi
      (j := (g' 44).toNat + 1) (gB := gOf σsww env) (by omega)
      (by rw [hg 17 (by decide) (by decide) (by decide)]; exact base17 hA)
      (by rw [hg 5 (by decide) (by decide) (by decide)]; exact (base0 hA hc).2.1)
      (by rw [g47, ← h43, ← g44n, off_mul8]) (by rw [g48, ← g44n, off_mul8])
  · obtain ⟨hi', h40, h41, hlt⟩ := hsc
    refine ⟨t, h, kk, kb, m, c, T, H, ctx, .mk a ks es, ?_, ⟨hi', ?_, ?_, hlt⟩, hi, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg 31 (by decide) (by decide) (by decide)]
      exact search_congr hs (by rw [hmem]; rfl) (df_leaf hm) fun j h1 h2 => hg j (by omega) (by omega) (by omega)
    · rw [hg 40 (by decide) (by decide) (by decide)]; exact h40
    · rw [hg 41 (by decide) (by decide) (by decide)]; exact h41
    · rw [hg 43 (by decide) (by decide) (by decide)]; exact h43
    · rw [hg 46 (by decide) (by decide) (by decide)]; exact h46
    · rw [hg 45 (by decide) (by decide) (by decide)]; exact h45
    · rw [g44n, hg 45 (by decide) (by decide) (by decide)]; exact hj1
    · rw [g44n]; exact htake

/-- Where the scan goes from a key or a word (`p`): the leaf edge, down an edge, found, the next key, or key
`i`'s words, each of smaller measure. -/
def ScanNext (rt : Runtime) (S : Nat) (σ0 : RtState) (f g : FormRs) (tf tg : Option Node) (m0 : MachineData)
    (i : Nat) (p : Pos) (g' : Nat → BitVec 64) (st' : MachineState) : Prop :=
  (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) vac (PVac rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
    μ .vac g'' < μ p g') ∨
  (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) sd (PSd rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
    μ .sd g'' < μ p g') ∨
  (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) fd (PFd rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
    μ .fd g'' < μ p g') ∨
  (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 (i + 1))
    (PSk rt σ0 m0 f g tf tg (i + 1)) g'' st' (rtRel σ0.own) ∧ μ (.sk (i + 1)) g'' < μ p g') ∨
  ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 i) (PSw rt σ0 m0 f g tf tg i) g'' st'
      (rtRel σ0.own) ∧
    μ (.sw i) g'' < μ p g'

omit [Host] in
/-- **Down an edge** from key `i` or its words: the child's height (31) one less, below the node's keys. -/
theorem mu_sdn [Kraken.Labels] {env : Env} {g' : Nat → BitVec 64} (he : env.vars = g') {e : Sym} {i : Nat}
    {p : Pos} (hp : p = .sk i ∨ p = .sw i) (h0 : 0 < (g' 31).toNat) :
    μ .sd (gOf (σsdn e) env) < μ p g' := by
  have e31 : (gOf (σsdn e) env 31).toNat + 1 = (g' 31).toNat := by
    show (BinOp.apply .sub .W64 (env.vars 31) (BitVec.ofNat 64 1)).toNat + 1 = _
    rw [he, ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_toNat (by show 1 % 2 ^ 64 ≤ _; omega)]
    show (g' 31).toNat - 1 % 2 ^ 64 + 1 = _
    omega
  have h22 : gOf (σsdn e) env 22 = g' 22 := by show env.vars 22 = _; rw [he]
  have h44 := (g' 44).isLt
  rcases hp with rfl | rfl <;> refine mu_loc h22 rfl ?_ <;> simp only [loc, upC] <;> rw [e31] <;>
    simp only [CB] <;> omega

omit [Host] in
/-- **The next key** from key `i` or its words. -/
theorem mu_sk1 [Kraken.Labels] {env : Env} {g' : Nat → BitVec 64} (he : env.vars = g') {i : Nat} {p : Pos}
    (hp : p = .sk i ∨ p = .sw i) (hi : i ≤ 11) : μ (.sk (i + 1)) (gOf [] env) < μ p g' := by
  have hg : gOf [] env = g' := funext fun j => by show env.vars j = _; rw [he]
  rw [hg]
  have h44 := (g' 44).isLt
  rcases hp with rfl | rfl <;> refine mu_loc rfl rfl ?_ <;> simp only [loc, upC] <;> simp only [CB] <;> omega

omit [Host] in
/-- **Key `i`'s first word** from key `i`. -/
theorem mu_sw0 [Kraken.Labels] {env : Env} {g' : Nat → BitVec 64} (he : env.vars = g') {i : Nat} :
    μ (.sw i) (gOf (σsw i) env) < μ (.sk i) g' := by
  have h31 : gOf (σsw i) env 31 = g' 31 := by show env.vars 31 = _; rw [he]
  have h22 : gOf (σsw i) env 22 = g' 22 := by show env.vars 22 = _; rw [he]
  have h44 := (gOf (σsw i) env 44).isLt
  refine mu_loc h22 rfl ?_
  simp only [loc, upC]
  rw [h31]
  omega

omit [Host] in
/-- **Key `i`'s next word.** -/
theorem mu_sww [Kraken.Labels] {env : Env} {g' : Nat → BitVec 64} (he : env.vars = g') {i : Nat}
    (hj : (g' 44).toNat + 1 < 2 ^ 64) : μ (.sw i) (gOf σsww env) < μ (.sw i) g' := by
  have h31 : gOf σsww env 31 = g' 31 := by show env.vars 31 = _; rw [he]
  have h22 : gOf σsww env 22 = g' 22 := by show env.vars 22 = _; rw [he]
  have h44 : (gOf σsww env 44).toNat = (g' 44).toNat + 1 := by
    show (BinOp.apply .add .W64 (env.vars 44) (BitVec.ofNat 64 1)).toNat = _
    rw [he]
    exact ProverAsm.Bus.X64.LayoutOf.DyingNext.add_one hj
  refine mu_loc h22 rfl ?_
  simp only [loc, upC]
  rw [h31, h44]
  omega

omit [Host] in
/-- A ghost's value from its `toNat`. -/
theorem eq_ofNat_toNat (x : BitVec 64) {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **At key `i`**: the end of the keys (the leaf edge or down the last edge), or key `i` against the
entry's key by length (found, down its edge, the next key) when one is empty, else its words. -/
theorem sk_gen (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {i : Nat}
    (hi11 : i ≤ 11) {S1 S2 S3 S4 S5 S6 S7 : SState}
    (hwk : run code jt cuts (sk 544 i).i (sk 544 i).S = some
      [⟨[(cLeaf, true), (cEnd i, true)], S1, .at 281⟩,
       ⟨[(cLeaf, false), (cEnd i, true)], S2, .at 239⟩,
       ⟨[(selEq (klS i) (.var 29) (klS i), true), (selLe (klS i) (.var 29) (klS i), true), (cMin0 i, true),
         (cEnd i, false)], S3, .at 243⟩,
       ⟨[(.not cLeaf, true), (selEq (klS i) (.var 29) (klS i), false), (selLe (klS i) (.var 29) (klS i), true),
         (cMin0 i, true), (cEnd i, false)], S4, .at 239⟩,
       ⟨[(.not cLeaf, false), (selEq (klS i) (.var 29) (klS i), false), (selLe (klS i) (.var 29) (klS i), true),
         (cMin0 i, true), (cEnd i, false)], S5, .at 281⟩,
       ⟨[(selLe (klS i) (.var 29) (klS i), false), (cMin0 i, true), (cEnd i, false)], S6, .at 205⟩,
       ⟨[(cMin0 i, false), (cEnd i, false)], S7, .at 218⟩])
    (w1 : writesWithin S1 [] = true) (w2 : writesWithin S2 [] = true) (w3 : writesWithin S3 [] = true)
    (w4 : writesWithin S4 [] = true) (w5 : writesWithin S5 [] = true) (w6 : writesWithin S6 [] = true)
    (w7 : writesWithin S7 [] = true)
    (ok1 : edgeOk2 (σvac (.var 40)) (sk 544 i) vac 6 S1 [] = true)
    (cv1 : ((sk 544 i).dirty ++ []).all (covered (σvac (.var 40)) [] (sk 544 i) vac) = true)
    (ok2 : edgeOk2 (σsdn (.var 40)) (sk 544 i) sd 6 S2 [] = true)
    (cv2 : ((sk 544 i).dirty ++ []).all (covered (σsdn (.var 40)) [] (sk 544 i) sd) = true)
    (ok3 : edgeOk2 (σfd i) (sk 544 i) fd 6 S3 [] = true)
    (cv3 : ((sk 544 i).dirty ++ []).all (covered (σfd i) [] (sk 544 i) fd) = true)
    (ok4 : edgeOk2 (σsdn (.lit i)) (sk 544 i) sd 6 S4 [] = true)
    (cv4 : ((sk 544 i).dirty ++ []).all (covered (σsdn (.lit i)) [] (sk 544 i) sd) = true)
    (ok5 : edgeOk2 (σvac (.lit i)) (sk 544 i) vac 6 S5 [] = true)
    (cv5 : ((sk 544 i).dirty ++ []).all (covered (σvac (.lit i)) [] (sk 544 i) vac) = true)
    (ok6 : edgeOk2 [] (sk 544 i) (sk 544 (i + 1)) 7 S6 [] = true)
    (cv6 : ((sk 544 i).dirty ++ []).all (covered [] [] (sk 544 i) (sk 544 (i + 1))) = true)
    (ok7 : edgeOk2 (σsw i) (sk 544 i) (sw 544 i) 7 S7 [] = true)
    (cv7 : ((sk 544 i).dirty ++ []).all (covered (σsw i) [] (sk 544 i) (sw 544 i)) = true)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 i) (PSk rt σ0 m0 f g tf tg i) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 i (.sk i) g') st := by
  have hc : Std0 (sk 544 i) = true := rfl
  have hAc : ScanCut (sk 544 i) := ⟨hc, rfl⟩
  obtain ⟨t, h, kk, kb, m, c, T, H, ctx, nd, hs, hsc⟩ := hA.p
  obtain ⟨a, ks, es⟩ := nd
  obtain ⟨σ, xs, hW, hCl, hAr, hPS, hn, h30⟩ := search_node hs
  have hb : ((sk 544 i).envAt k g' st.data).base 6 = a := by rw [scanCut_base hAc]; exact h30
  have hl11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
  obtain ⟨hiL, h40, h41, hlt⟩ := id hsc
  set env := (sk 544 i).envAt k g' st.data with henv
  have hks : Node.keys (.mk a ks es) = ks := rfl
  rw [hks] at hiL h40 h41 hlt
  have eEnd : (cEnd i).eval env = decide (i = ks.length) := cEnd_eval hi11 hl11 hb h41
  have eLeaf : cLeaf.eval env = decide ((g' 31).toNat = 0) := cLeaf_eval
  have h29 : (g' 29).toNat = m.length := hCl.1
  have e29 : (Sym.var 29).eval env = BitVec.ofNat 64 m.length := eq_ofNat_toNat _ h29
  -- not at the end: key `i`'s facts and the comparison by lengths
  have hkey : ∀ hi : i < ks.length, (klS i).eval env = BitVec.ofNat 64 ks[i].2.1.length ∧
      ks[i].2.1.length < 2 ^ 63 := fun hi => by
    obtain ⟨-, hkl, hle, h63, -⟩ := node_key hn hb rfl hi
    exact ⟨hkl, by omega⟩
  have hsel : ∀ hi : i < ks.length,
      (selEq (klS i) (.var 29) (klS i)).eval env = decide (m.length = ks[i].2.1.length) ∧
      (selLe (klS i) (.var 29) (klS i)).eval env = decide (m.length ≤ ks[i].2.1.length) := fun hi =>
    sel_cmp (by have := (g' 29).isLt; omega) (by have := (hkey hi).2; omega) e29 (hkey hi).1
  have hmin : ∀ hi : i < ks.length, (cMin0 i).eval env = decide (min ks[i].2.1.length m.length = 0) :=
    fun hi => cMin0_eval (by have := (hkey hi).2; omega) (by have := (g' 29).isLt; omega) (hkey hi).1 h29
  have hlen : ∀ hi : i < ks.length, min ks[i].2.1.length m.length = 0 →
      monoCmp m ks[i].2.1 = compare m.length ks[i].2.1.length := fun hi h0 =>
    monoCmp_len (by rw [show min m.length ks[i].2.1.length = 0 by omega]; rfl)
  have hfk_end : i = ks.length → findKey m ks = (ks.length, false) := fun he =>
    findKey_end fun j hj _ => hlt j hj (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hwk ⟨trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the end, at a leaf: the leaf edge after the last key
    have he : i = ks.length := by have : (cEnd i).eval env = true := hcd.2.1; rw [eEnd] at this; simpa using this
    have h31 : (g' 31).toNat = 0 := by have : cLeaf.eval env = true := hcd.1; rw [eLeaf] at this; simpa using this
    refine .done _ (.inl ⟨_, out_vac (nd := .mk a ks es) hAc hA (h31 ▸ hs) hm hpc w1 ok1 cv1 ?_ h40, mu_rank rfl
        (by simp [Pos.Ok]) (by simp [rank])⟩)
    show findKey m ks = ((g' 40).toNat, false)
    rw [h40]; exact hfk_end he
  · -- the end, above a leaf: down the last edge
    have he : i = ks.length := by have : (cEnd i).eval env = true := hcd.2.1; rw [eEnd] at this; simpa using this
    have h31 : (g' 31).toNat ≠ 0 := by have : cLeaf.eval env = false := hcd.1; rw [eLeaf] at this; simpa using this
    refine .done _ (.inr (.inl ⟨_, out_sd hpre hS hAc hA hs (by omega) hm hpc w2 ok2 cv2 ?_, mu_sdn (g' := g') rfl
        (.inl rfl) (by omega)⟩))
    show findKey m ks = ((g' 40).toNat, false)
    rw [h40]; exact hfk_end he
  · -- found by length
    have hi : i < ks.length := by
      have : (cEnd i).eval env = false := hcd.2.2.2.1; rw [eEnd] at this; simp at this; omega
    have h0 : min ks[i].2.1.length m.length = 0 := by
      have : (cMin0 i).eval env = true := hcd.2.2.1; rw [hmin hi] at this; simpa using this
    have hq : m.length = ks[i].2.1.length := by
      have : (selEq (klS i) (.var 29) (klS i)).eval env = true := hcd.1; rw [(hsel hi).1] at this; simpa using this
    have heq : monoCmp m ks[i].2.1 = .eq := by rw [hlen hi h0, hq]; exact Nat.compare_eq_eq.mpr rfl
    exact .done _ (.inr (.inr (.inl ⟨_, out_fd hAc hA hs hm hpc w3 (by omega) ok3 cv3
      (by rw [hks, findKey_at hi (fun j hj hj' => hlt j hj hj') heq (by decide)]; rfl), mu_rank rfl (by simp [Pos.Ok])
          (by simp [rank])⟩)))
  · -- below key `i` by length, above a leaf: down edge `i`
    have hi : i < ks.length := by
      have : (cEnd i).eval env = false := hcd.2.2.2.2.1; rw [eEnd] at this; simp at this; omega
    have h31 : (g' 31).toNat ≠ 0 := by
      have : (SBool.not cLeaf).eval env = true := hcd.1
      simp only [SBool.eval, eLeaf] at this; simpa using this
    have h0 : min ks[i].2.1.length m.length = 0 := by
      have : (cMin0 i).eval env = true := hcd.2.2.2.1; rw [hmin hi] at this; simpa using this
    have hne : m.length ≠ ks[i].2.1.length := by
      have : (selEq (klS i) (.var 29) (klS i)).eval env = false := hcd.2.1; rw [(hsel hi).1] at this; simpa using this
    have hle : m.length ≤ ks[i].2.1.length := by
      have : (selLe (klS i) (.var 29) (klS i)).eval env = true := hcd.2.2.1; rw [(hsel hi).2] at this; simpa using this
    have hltc : monoCmp m ks[i].2.1 = .lt := by rw [hlen hi h0]; exact Nat.compare_eq_lt.mpr (by omega)
    refine .done _ (.inr (.inl ⟨_, out_sd hpre hS hAc hA hs (by omega) hm hpc w4 ok4 cv4 ?_, mu_sdn (g' := g') rfl
        (.inl rfl) (by omega)⟩))
    show findKey m ks = ((BitVec.ofNat 64 i).toNat, false)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), findKey_at hi (fun j hj hj' => hlt j hj hj') hltc (by decide)]
    rfl
  · -- below key `i` by length, at a leaf: the leaf edge `i`
    have hi : i < ks.length := by
      have : (cEnd i).eval env = false := hcd.2.2.2.2.1; rw [eEnd] at this; simp at this; omega
    have h31 : (g' 31).toNat = 0 := by
      have : (SBool.not cLeaf).eval env = false := hcd.1
      simp only [SBool.eval, eLeaf] at this; simpa using this
    have h0 : min ks[i].2.1.length m.length = 0 := by
      have : (cMin0 i).eval env = true := hcd.2.2.2.1; rw [hmin hi] at this; simpa using this
    have hne : m.length ≠ ks[i].2.1.length := by
      have : (selEq (klS i) (.var 29) (klS i)).eval env = false := hcd.2.1; rw [(hsel hi).1] at this; simpa using this
    have hle : m.length ≤ ks[i].2.1.length := by
      have : (selLe (klS i) (.var 29) (klS i)).eval env = true := hcd.2.2.1; rw [(hsel hi).2] at this; simpa using this
    have hltc : monoCmp m ks[i].2.1 = .lt := by rw [hlen hi h0]; exact Nat.compare_eq_lt.mpr (by omega)
    refine .done _ (.inl ⟨_, out_vac (nd := .mk a ks es) hAc hA (h31 ▸ hs) hm hpc w5 ok5 cv5 ?_ h40, mu_rank rfl
        (by simp [Pos.Ok]) (by simp [rank])⟩)
    show findKey m ks = ((BitVec.ofNat 64 i).toNat, false)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), findKey_at hi (fun j hj hj' => hlt j hj hj') hltc (by decide)]
    rfl
  · -- above key `i` by length: the next key
    have hi : i < ks.length := by
      have : (cEnd i).eval env = false := hcd.2.2.1; rw [eEnd] at this; simp at this; omega
    have h0 : min ks[i].2.1.length m.length = 0 := by
      have : (cMin0 i).eval env = true := hcd.2.1; rw [hmin hi] at this; simpa using this
    have hgt : ¬m.length ≤ ks[i].2.1.length := by
      have : (selLe (klS i) (.var 29) (klS i)).eval env = false := hcd.1; rw [(hsel hi).2] at this; simpa using this
    have hgtc : monoCmp m ks[i].2.1 = .gt := by rw [hlen hi h0]; exact Nat.compare_eq_gt.mpr (by omega)
    exact .done _ (.inr (.inr (.inr
        (.inl ⟨_, out_sk hA hs hsc hm hpc w6 ok6 cv6 hi hgtc, mu_sk1 (g' := g') rfl (.inl rfl) hi11⟩))))
  · -- both keys with words: key `i`'s words
    have hi : i < ks.length := by
      have : (cEnd i).eval env = false := hcd.2.1; rw [eEnd] at this; simp at this; omega
    have h0 : min ks[i].2.1.length m.length ≠ 0 := by
      have : (cMin0 i).eval env = false := hcd.1; rw [hmin hi] at this; simpa using this
    exact .done _ (.inr (.inr (.inr
        (.inr ⟨_, out_sw hpre hS hA hs hsc hm hpc w7 ok7 cv7 hi (by omega), mu_sw0 (g' := g') rfl⟩))))

omit [Host] in
/-- `cmpq` of two words, negated: they differ. -/
theorem cWne_eval [Kraken.Labels] {env : Env} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h8 : (Sym.load 8 0 8).eval env = BitVec.ofNat 64 x) (h7 : (Sym.load 7 0 8).eval env = BitVec.ofNat 64 y) :
    cWne.eval env = !decide (x = y) := by
  show (!CmpOp.apply .eq .W64 ((Sym.load 8 0 8).eval env) ((Sym.load 7 0 8).eval env)) = _
  rw [eq64, h8, h7]
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h ((ofNat_inj hx hy).mp e)
    simp [h, this]

omit [Host] in
/-- Words left: the shorter length is not the next word's index. -/
theorem cMore_eval [Kraken.Labels] {env : Env} {j n : Nat} (hn : n < 2 ^ 64) (hj : j + 1 < 2 ^ 64)
    (h44 : (env.vars 44).toNat = j) (h45 : (env.vars 45).toNat = n) : cMore.eval env = !decide (n = j + 1) := by
  show (!CmpOp.apply .eq .W64 (env.vars 45) (BinOp.apply .add .W64 (env.vars 44) (BitVec.ofNat 64 1))) = _
  rw [eq64, add1_eq, eq_ofNat_toNat _ h45, eq_ofNat_toNat _ h44,
    show BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) from (BitVec.ofNat_add _ _).symm]
  by_cases h : n = j + 1
  · subst h; simp
  · have : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (j + 1) := fun e => h ((ofNat_inj hn hj).mp e)
    simp [h, this]

/-- The words' comparison byte's register: key `i`'s length. -/
abbrev wS : Sym := .var 46

/-- **At key `i`'s word `j`**: the words differ (the order: found impossible, down edge `i`, the leaf edge
`i`, the next key) or agree (the next word, or past the shorter length the lengths' order). -/
theorem sw_gen (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {i : Nat}
    {S0 S1 S2 S3 S4 S5 S6 S7 S8 : SState}
    (hwk : run code jt cuts (sw 544 i).i (sw 544 i).S = some
      [⟨[(selEq wS (.load 8 0 8) (.load 7 0 8), true), (selLe wS (.load 8 0 8) (.load 7 0 8), true),
         (cWne, true)], S0, .at 243⟩,
       ⟨[(.not cLeaf, true), (selEq wS (.load 8 0 8) (.load 7 0 8), false),
         (selLe wS (.load 8 0 8) (.load 7 0 8), true), (cWne, true)], S1, .at 239⟩,
       ⟨[(.not cLeaf, false), (selEq wS (.load 8 0 8) (.load 7 0 8), false),
         (selLe wS (.load 8 0 8) (.load 7 0 8), true), (cWne, true)], S2, .at 281⟩,
       ⟨[(selLe wS (.load 8 0 8) (.load 7 0 8), false), (cWne, true)], S3, .at 205⟩,
       ⟨[(cMore, true), (cWne, false)], S4, .at 218⟩,
       ⟨[(selEq wS (.var 29) wS, true), (selLe wS (.var 29) wS, true), (cMore, false), (cWne, false)], S5, .at 243⟩,
       ⟨[(.not cLeaf, true), (selEq wS (.var 29) wS, false), (selLe wS (.var 29) wS, true), (cMore, false),
         (cWne, false)], S6, .at 239⟩,
       ⟨[(.not cLeaf, false), (selEq wS (.var 29) wS, false), (selLe wS (.var 29) wS, true), (cMore, false),
         (cWne, false)], S7, .at 281⟩,
       ⟨[(selLe wS (.var 29) wS, false), (cMore, false), (cWne, false)], S8, .at 205⟩])
    (w1 : writesWithin S1 [] = true) (w2 : writesWithin S2 [] = true) (w3 : writesWithin S3 [] = true)
    (w4 : writesWithin S4 [] = true) (w5 : writesWithin S5 [] = true) (w6 : writesWithin S6 [] = true)
    (w7 : writesWithin S7 [] = true) (w8 : writesWithin S8 [] = true)
    (ok1 : edgeOk2 (σsdn (.lit i)) (sw 544 i) sd 6 S1 [] = true)
    (cv1 : ((sw 544 i).dirty ++ []).all (covered (σsdn (.lit i)) [] (sw 544 i) sd) = true)
    (ok2 : edgeOk2 (σvac (.lit i)) (sw 544 i) vac 6 S2 [] = true)
    (cv2 : ((sw 544 i).dirty ++ []).all (covered (σvac (.lit i)) [] (sw 544 i) vac) = true)
    (ok3 : edgeOk2 [] (sw 544 i) (sk 544 (i + 1)) 7 S3 [] = true)
    (cv3 : ((sw 544 i).dirty ++ []).all (covered [] [] (sw 544 i) (sk 544 (i + 1))) = true)
    (ok4 : edgeOk2 σsww (sw 544 i) (sw 544 i) 7 S4 [] = true)
    (cv4 : ((sw 544 i).dirty ++ []).all (covered σsww [] (sw 544 i) (sw 544 i)) = true)
    (ok5 : edgeOk2 (σfd i) (sw 544 i) fd 6 S5 [] = true)
    (cv5 : ((sw 544 i).dirty ++ []).all (covered (σfd i) [] (sw 544 i) fd) = true)
    (ok6 : edgeOk2 (σsdn (.lit i)) (sw 544 i) sd 6 S6 [] = true)
    (cv6 : ((sw 544 i).dirty ++ []).all (covered (σsdn (.lit i)) [] (sw 544 i) sd) = true)
    (ok7 : edgeOk2 (σvac (.lit i)) (sw 544 i) vac 6 S7 [] = true)
    (cv7 : ((sw 544 i).dirty ++ []).all (covered (σvac (.lit i)) [] (sw 544 i) vac) = true)
    (ok8 : edgeOk2 [] (sw 544 i) (sk 544 (i + 1)) 7 S8 [] = true)
    (cv8 : ((sw 544 i).dirty ++ []).all (covered [] [] (sw 544 i) (sk 544 (i + 1))) = true)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sw 544 i) (PSw rt σ0 m0 f g tf tg i) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (ScanNext (k := k) rt S σ0 f g tf tg m0 i (.sw i) g') st := by
  have hc : Std0 (sw 544 i) = true := rfl
  have hAc : ScanCut (sw 544 i) := ⟨hc, rfl⟩
  obtain ⟨t, h, kk, kb, m, c, T, H, ctx, nd, hs, hsc, hi, h43, h46, h45, hj, htake⟩ := hA.p
  obtain ⟨a, ks, es⟩ := nd
  obtain ⟨σ, xs, hW, hCl, hAr, hPS, hn, h30⟩ := search_node hs
  have hb : ((sw 544 i).envAt k g' st.data).base 6 = a := by rw [scanCut_base hAc]; exact h30
  have hks : Node.keys (.mk a ks es) = ks := rfl
  rw [hks] at hi
  simp only [hks] at h43 h46 h45 htake
  have hi11 : i ≤ 11 := by rw [NodeAt.eq_def] at hn; have := hn.1; omega
  obtain ⟨-, -, hle, h63, -, hkw⟩ := node_key hn hb rfl hi
  set env := (sw 544 i).envAt k g' st.data with henv
  set j := (g' 44).toNat with hjdef
  have hjm : j < m.length := by omega
  have hjk : j < ks[i].2.1.length := by omega
  have h29 : (g' 29).toNat = m.length := hCl.1
  -- the two words
  have hal : ∀ x r o, (sw 544 i).S.aliases.lookup x = some (r, o) → x.eval env = env.base r + BitVec.ofInt 64 o :=
    hA.m.aliases
  have b7 : env.base 7 = off ks[i].1.ptr (8 * j) := by
    have := hal (mkAdd64 (.var 43) (mkBin .mul .W64 (.var 44) (.lit 8))) 7 0 rfl
    rw [eval_mkAdd64, eval_mkBin, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, off_mul8, ← h43]; rfl
  have b8 : env.base 8 = off (g' 28) (8 * j) := by
    have := hal (mkAdd64 (.var 28) (mkBin .mul .W64 (.var 44) (.lit 8))) 8 0 rfl
    rw [eval_mkAdd64, eval_mkBin, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, off_mul8]; rfl
  have uk := hkw j hjk
  have um := hCl.2.1 j hjm
  have l7 : (Sym.load 7 0 8).eval env = BitVec.ofNat 64 ks[i].2.1[j] :=
    load_usize (by rw [b7, BitVec.add_zero]; exact uk)
  have l8 : (Sym.load 8 0 8).eval env = BitVec.ofNat 64 m[j] :=
    load_usize (by rw [b8, BitVec.add_zero]; exact um)
  have eWne := cWne_eval um.1 uk.1 l8 l7
  have selw := sel_cmp (env := env) (w := wS) um.1 uk.1 l8 l7
  have e29 : (Sym.var 29).eval env = BitVec.ofNat 64 m.length := eq_ofNat_toNat _ h29
  have e46 : (wS).eval env = BitVec.ofNat 64 ks[i].2.1.length := eq_ofNat_toNat _ h46
  have sell := sel_cmp (env := env) (w := wS) (by have := (g' 29).isLt; omega) (by omega) e29 e46
  have eMore := cMore_eval (env := env) (j := j) (n := min m.length ks[i].2.1.length)
    (by have := (g' 45).isLt; omega) (by have := (g' 45).isLt; omega) rfl h45
  have eLeaf : cLeaf.eval env = decide ((g' 31).toNat = 0) := cLeaf_eval
  have hlt : ∀ j' (hj' : j' < ks.length), j' < i → monoCmp m ks[j'].2.1 = .gt := hsc.2.2.2
  -- the words differ: their order
  have hword : m[j] ≠ ks[i].2.1[j] → monoCmp m ks[i].2.1 = compare m[j] ks[i].2.1[j] := fun hne =>
    monoCmp_word htake hjm hjk hne
  -- they agree to the shorter length: the lengths'
  have hlens : m[j] = ks[i].2.1[j] → min m.length ks[i].2.1.length = j + 1 →
      monoCmp m ks[i].2.1 = compare m.length ks[i].2.1.length := fun he hmin =>
    monoCmp_len (by rw [hmin]; exact take_succ_of_eq htake hjm hjk he)
  have hl11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
  have hlit : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfk : ∀ o, monoCmp m ks[i].2.1 = o → o ≠ .gt → findKey m (Node.mk a ks es).keys = (i, o == .eq) :=
    fun o ho hne => findKey_at hi hlt ho hne
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hwk ⟨trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- equal words that differ: no such state
    have h1 : m[j] = ks[i].2.1[j] := by
      have : (selEq wS (.load 8 0 8) (.load 7 0 8)).eval env = true := hcd.1; rw [selw.1] at this; simpa using this
    have h2 : m[j] ≠ ks[i].2.1[j] := by
      have : cWne.eval env = true := hcd.2.2.1; rw [eWne] at this; simpa using this
    exact absurd h1 h2
  · -- below at word `j`, above a leaf: down edge `i`
    have hne : m[j] ≠ ks[i].2.1[j] := by
      have : cWne.eval env = true := hcd.2.2.2.1; rw [eWne] at this; simpa using this
    have hle' : m[j] ≤ ks[i].2.1[j] := by
      have : (selLe wS (.load 8 0 8) (.load 7 0 8)).eval env = true := hcd.2.2.1; rw [selw.2] at this; simpa using this
    have h31 : (g' 31).toNat ≠ 0 := by
      have : (SBool.not cLeaf).eval env = true := hcd.1; simp only [SBool.eval, eLeaf] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .lt := by rw [hword hne]; exact Nat.compare_eq_lt.mpr (by omega)
    refine .done _ (.inr (.inl ⟨_, out_sd hpre hS hAc hA hs (by omega) hm hpc w1 ok1 cv1 ?_, mu_sdn (g' := g') rfl
        (.inr rfl) (by omega)⟩))
    show _ = ((BitVec.ofNat 64 i).toNat, false)
    rw [hlit, hfk _ ho (by decide)]; rfl
  · -- below at word `j`, at a leaf: the leaf edge `i`
    have hne : m[j] ≠ ks[i].2.1[j] := by
      have : cWne.eval env = true := hcd.2.2.2.1; rw [eWne] at this; simpa using this
    have hle' : m[j] ≤ ks[i].2.1[j] := by
      have : (selLe wS (.load 8 0 8) (.load 7 0 8)).eval env = true := hcd.2.2.1; rw [selw.2] at this; simpa using this
    have h31 : (g' 31).toNat = 0 := by
      have : (SBool.not cLeaf).eval env = false := hcd.1; simp only [SBool.eval, eLeaf] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .lt := by rw [hword hne]; exact Nat.compare_eq_lt.mpr (by omega)
    refine .done _ (.inl ⟨_, out_vac (nd := .mk a ks es) hAc hA (h31 ▸ hs) hm hpc w2 ok2 cv2 ?_ hsc.2.1, mu_rank rfl
        (by simp [Pos.Ok]) (by simp [rank])⟩)
    show _ = ((BitVec.ofNat 64 i).toNat, false)
    rw [hlit, hfk _ ho (by decide)]; rfl
  · -- above at word `j`: the next key
    have hne : m[j] ≠ ks[i].2.1[j] := by
      have : cWne.eval env = true := hcd.2.1; rw [eWne] at this; simpa using this
    have hgt : ¬m[j] ≤ ks[i].2.1[j] := by
      have : (selLe wS (.load 8 0 8) (.load 7 0 8)).eval env = false := hcd.1; rw [selw.2] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .gt := by rw [hword hne]; exact Nat.compare_eq_gt.mpr (by omega)
    exact .done _ (.inr (.inr (.inr
        (.inl ⟨_, out_sk hA hs hsc hm hpc w3 ok3 cv3 hi ho, mu_sk1 (g' := g') rfl (.inr rfl) hi11⟩))))
  · -- equal, words left: the next word
    have he : m[j] = ks[i].2.1[j] := by
      have : cWne.eval env = false := hcd.2.1; rw [eWne] at this; simpa using this
    have hmore : min m.length ks[i].2.1.length ≠ j + 1 := by
      have : cMore.eval env = true := hcd.1; rw [eMore] at this; simpa using this
    exact .done _ (.inr (.inr (.inr (.inr ⟨_, out_sww hpre hS hA hs hsc hi h43 h46 h45
      (take_succ_of_eq htake hjm hjk he) (by omega) hm hpc w4 ok4 cv4, mu_sww (g' := g') rfl
          (by have := (g' 45).isLt; omega)⟩))))
  · -- equal to the shorter length, equal lengths: found
    have he : m[j] = ks[i].2.1[j] := by
      have : cWne.eval env = false := hcd.2.2.2.1; rw [eWne] at this; simpa using this
    have hmin : min m.length ks[i].2.1.length = j + 1 := by
      have : cMore.eval env = false := hcd.2.2.1; rw [eMore] at this; simpa using this
    have hq : m.length = ks[i].2.1.length := by
      have : (selEq wS (.var 29) wS).eval env = true := hcd.1; rw [sell.1] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .eq := by rw [hlens he hmin, hq]; exact Nat.compare_eq_eq.mpr rfl
    exact .done _ (.inr (.inr (.inl ⟨_, out_fd hAc hA hs hm hpc w5 (by omega) ok5 cv5
      (by rw [hfk _ ho (by decide)]; rfl), mu_rank rfl (by simp [Pos.Ok]) (by simp [rank])⟩)))
  · -- equal to the shorter length, the key shorter, above a leaf: down edge `i`
    have he : m[j] = ks[i].2.1[j] := by
      have : cWne.eval env = false := hcd.2.2.2.2.1; rw [eWne] at this; simpa using this
    have hmin : min m.length ks[i].2.1.length = j + 1 := by
      have : cMore.eval env = false := hcd.2.2.2.1; rw [eMore] at this; simpa using this
    have hne : m.length ≠ ks[i].2.1.length := by
      have : (selEq wS (.var 29) wS).eval env = false := hcd.2.1; rw [sell.1] at this; simpa using this
    have hle' : m.length ≤ ks[i].2.1.length := by
      have : (selLe wS (.var 29) wS).eval env = true := hcd.2.2.1; rw [sell.2] at this; simpa using this
    have h31 : (g' 31).toNat ≠ 0 := by
      have : (SBool.not cLeaf).eval env = true := hcd.1; simp only [SBool.eval, eLeaf] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .lt := by rw [hlens he hmin]; exact Nat.compare_eq_lt.mpr (by omega)
    refine .done _ (.inr (.inl ⟨_, out_sd hpre hS hAc hA hs (by omega) hm hpc w6 ok6 cv6 ?_, mu_sdn (g' := g') rfl
        (.inr rfl) (by omega)⟩))
    show _ = ((BitVec.ofNat 64 i).toNat, false)
    rw [hlit, hfk _ ho (by decide)]; rfl
  · -- the key shorter, at a leaf: the leaf edge `i`
    have he : m[j] = ks[i].2.1[j] := by
      have : cWne.eval env = false := hcd.2.2.2.2.1; rw [eWne] at this; simpa using this
    have hmin : min m.length ks[i].2.1.length = j + 1 := by
      have : cMore.eval env = false := hcd.2.2.2.1; rw [eMore] at this; simpa using this
    have hne : m.length ≠ ks[i].2.1.length := by
      have : (selEq wS (.var 29) wS).eval env = false := hcd.2.1; rw [sell.1] at this; simpa using this
    have hle' : m.length ≤ ks[i].2.1.length := by
      have : (selLe wS (.var 29) wS).eval env = true := hcd.2.2.1; rw [sell.2] at this; simpa using this
    have h31 : (g' 31).toNat = 0 := by
      have : (SBool.not cLeaf).eval env = false := hcd.1; simp only [SBool.eval, eLeaf] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .lt := by rw [hlens he hmin]; exact Nat.compare_eq_lt.mpr (by omega)
    refine .done _ (.inl ⟨_, out_vac (nd := .mk a ks es) hAc hA (h31 ▸ hs) hm hpc w7 ok7 cv7 ?_ hsc.2.1, mu_rank rfl
        (by simp [Pos.Ok]) (by simp [rank])⟩)
    show _ = ((BitVec.ofNat 64 i).toNat, false)
    rw [hlit, hfk _ ho (by decide)]; rfl
  · -- the key longer: the next key
    have he : m[j] = ks[i].2.1[j] := by
      have : cWne.eval env = false := hcd.2.2.1; rw [eWne] at this; simpa using this
    have hmin : min m.length ks[i].2.1.length = j + 1 := by
      have : cMore.eval env = false := hcd.2.1; rw [eMore] at this; simpa using this
    have hgt : ¬m.length ≤ ks[i].2.1.length := by
      have : (selLe wS (.var 29) wS).eval env = false := hcd.1; rw [sell.2] at this; simpa using this
    have ho : monoCmp m ks[i].2.1 = .gt := by rw [hlens he hmin]; exact Nat.compare_eq_gt.mpr (by omega)
    exact .done _ (.inr (.inr (.inr
        (.inl ⟨_, out_sk hA hs hsc hm hpc w8 ok8 cv8 hi ho, mu_sk1 (g' := g') rfl (.inr rfl) hi11⟩))))

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
