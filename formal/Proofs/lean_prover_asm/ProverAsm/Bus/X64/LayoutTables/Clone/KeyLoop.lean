module

public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafKit

/-!
# `clone_subtree`: a key's copy, in either loop

Both loops copy key `i` the same way: a nonempty key's `malloc` (`key_malloc`), a null buffer's stop
(`key_null`), the key's `memcpy` into its buffer (`key_copy`). The node being built is region 5 of
the cuts, at ghost `K.a`; the key's buffer is ghost `K.b`; `K.C` is what the loop knows of the node
so far (`Copy`). The leaf loop's node is ghost 20 and its buffer ghost 21, the internal loop's ghost
29 and 32.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_usize load_word)
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-! ## The source's key -/

/-- `n`'s key `i`: its buffer's words at `8 + 24 i` and its value at `272 + 24 i`. -/
theorem src_key {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node}
    (hn : NodeAt d h par n) {i : Nat} (hi : i < (keysOf n).length) :
    UsizesAt d (off n.addr (8 + 24 * i)) (keysOf n)[i].1 (keysOf n)[i].2.1 ∧
      EsAt d (off n.addr (272 + 24 * i)) [(keysOf n)[i].2.2] := by
  obtain ⟨a, keys, es⟩ := n
  rw [NodeAt.eq_def] at hn
  exact hn.2.2.2.1 i hi

/-- A key's buffer, when it has bytes, is a block of its node. -/
theorem key_mem {n : Node} {i : Nat} (hi : i < (keysOf n).length) (hc : (keysOf n)[i].1.cap ≠ 0) :
    ((keysOf n)[i].1.ptr, 8 * (keysOf n)[i].1.cap) ∈ n.blocks := by
  obtain ⟨a, keys, es⟩ := n
  rw [blocks_mk]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩))
  simp [Buf.block, hc]

/-- **Copied `usize`s**: bytes copied from `usize`s hold them. -/
theorem usizes_copy {d d' : DataMem} {s t : BitVec 64} {xs : List Nat}
    (hs : ∀ j (hj : j < xs.length), UsizeAt d (off s (8 * j)) xs[j])
    (hb : BytesAt d' t (NativeRustcX64.bytesOf d s (8 * xs.length))) :
    ∀ j (hj : j < xs.length), UsizeAt d' (off t (8 * j)) xs[j] := by
  intro j hj
  refine ⟨(hs j hj).1, fun u hu => ?_⟩
  have hu8 : u < 8 := by simpa [wordBytes] using hu
  have h2 := (hs j hj).2 u hu
  have h1 := hb (8 * j + u) (by simp [NativeRustcX64.bytesOf]; omega)
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
  rw [h1]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h2]
  rfl

/-! ## The loop's conditions -/

/-- Key `i` is empty: `testq` of its length. -/
def cZ (i : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.load 4 (24 + 24 * i) 8) (.load 4 (24 + 24 * i) 8)) (.lit 0)

/-- A key after key `i`: `cmpq` of `i + 1` with the source's length. -/
def cN (i : Nat) : SBool := .cmp .ult .W64 (.lit (i + 1)) (.un (.zext .W16) .W32 (.load 4 538 2))

/-- A node's length word and its bound. -/
theorem nodeAt_len {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node}
    (hn : NodeAt d h par n) : (keysOf n).length ≤ 11 ∧ WordAt d (off n.addr 538) 2 (keysOf n).length := by
  obtain ⟨a, keys, es⟩ := n
  rw [NodeAt.eq_def] at hn
  exact ⟨hn.1, hn.2.1⟩


/-! ## A key's copy -/

/-- The node a loop builds: its ghost `a`, the key buffer's ghost `b`, its height `ht`, and what the
loop knows of it (`C`). -/
structure Copy where
  a : Nat
  b : Nat
  ht : Nat
  C : (Nat → BitVec 64) → Node → Prop

/-- Key `i` of the source: its buffer (22), its length (23) and its bytes (24) the ghosts'; the copy
so far a node at ghost `K.a` that `K.C` describes, and the spare blocks `xs`. -/
def KeyAt [Kraken.Labels] (K : Copy) (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Node)
    (i : Nat) (g : Nat → BitVec 64) (d : MachineData) (key : Buf × List Nat × E)
    (xs : List (BitVec 64 × Nat)) : Prop :=
  (keysOf n)[i]? = some key ∧ g 22 = key.1.ptr ∧ (g 23).toNat = key.2.1.length ∧
    (g 24).toNat = 8 * key.2.1.length ∧ 0 < key.2.1.length ∧ ∃ σ t,
      K.C g t ∧ t.addr = g K.a ∧ Built rt σ0 m0 σ d K.ht t xs

/-- After the key's `malloc`: its result (`K.b`) null with no spare block, or the key's new buffer. -/
def Pk [Kraken.Labels] (K : Copy) (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ key, (g K.b = 0 ∧ KeyAt K rt σ0 m0 n i g d key []) ∨
    (g K.b ≠ 0 ∧ (g K.b).toNat % 8 = 0 ∧ KeyAt K rt σ0 m0 n i g d key [(g K.b, 8 * key.2.1.length)])

/-- Before the key's `memcpy`: the key's new buffer. -/
def Pq [Kraken.Labels] (K : Copy) (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ key, g K.b ≠ 0 ∧ (g K.b).toNat % 8 = 0 ∧
    KeyAt K rt σ0 m0 n i g d key [(g K.b, 8 * key.2.1.length)]

/-- After the key's `memcpy`: the key's new buffer holds the key. -/
def Pc [Kraken.Labels] (K : Copy) (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ key, g K.b ≠ 0 ∧ (g K.b).toNat % 8 = 0 ∧
    KeyAt K rt σ0 m0 n i g d key [(g K.b, 8 * key.2.1.length)] ∧
    ∀ j (hj : j < key.2.1.length), UsizeAt d.dmem (off (g K.b) (8 * j)) key.2.1[j]

/-- The ghosts after a key's `malloc`: the key's buffer, length and bytes. -/
def σk (i : Nat) : List (Nat × Sym) :=
  [(22, .load 4 (16 + 24 * i) 8), (23, .load 4 (24 + 24 * i) 8),
    (24, .bin .mul .W64 (.load 4 (24 + 24 * i) 8) (.lit 8))]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The source's words at a cut: key `i`'s buffer, length and the source's length. -/
theorem src_loads (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true) {sz : Nat}
    (h4 : c.rs[4]? = some (4, sz)) {i : Nat} (hi : i < (keysOf n).length) :
    (c.envAt k g st.data).load 4 (16 + 24 * i) 8 = (keysOf n)[i].1.ptr ∧
      (c.envAt k g st.data).load 4 (24 + 24 * i) 8 = BitVec.ofNat 64 (keysOf n)[i].2.1.length ∧
      (c.envAt k g st.data).load 4 538 2 = BitVec.ofNat 64 (keysOf n).length ∧
      (keysOf n).length ≤ 11 ∧ (keysOf n)[i].2.1.length ≤ (keysOf n)[i].1.cap ∧
      (keysOf n)[i].1.cap < 2 ^ 63 := by
  have hsrc := src_at hpre hS hA hc
  obtain ⟨⟨⟨-, u8, u16, hle, h63, -⟩, -⟩, -⟩ := src_key hsrc hi
  obtain ⟨hl11, hlen⟩ := nodeAt_len hsrc
  rw [off_off, show 8 + 24 * i + 8 = 16 + 24 * i by omega] at u8
  rw [off_off, show 8 + 24 * i + 16 = 24 + 24 * i by omega] at u16
  refine ⟨?_, src_word hA hpre h4 u16, ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide)
    (by rw [Env.base_eq (src_region hA hpre h4)]; exact hlen) (by omega), hl11, hle, h63⟩
  rw [src_word hA hpre h4 u8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A key's bytes fit**: a key with entries has a buffer of `8 cap` bytes that does not wrap,
at a nonzero address. -/
theorem key_size (hpre : ClonePre rt S σ0 h par n m0) {i : Nat} (hi : i < (keysOf n).length)
    (hL : (keysOf n)[i].2.1.length ≠ 0) : 8 * (keysOf n)[i].1.cap < 2 ^ 64 := by
  obtain ⟨⟨⟨-, -, -, hle, -, hp0, -⟩, -⟩, -⟩ := src_key (pre_parts hpre).2.2.2.2.2.1 hi
  have hkb := key_mem hi (by omega)
  have hnw := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ hkb)).1.1
  unfold NoWrap at hnw
  have : (keysOf n)[i].1.ptr.toNat ≠ 0 := fun h0 => hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  dsimp only at hnw
  omega

omit [Host] in
/-- The source's node block. -/
theorem src_block (n : Node) : (n.addr, Node.size (edgesOf n)) ∈ n.blocks := by
  obtain ⟨a, keys, es⟩ := n
  rw [blocks_mk]; exact List.mem_cons_self

/-- A cut with the source at region 4 is standard. -/
theorem src_std (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true)
    (h4 : c.rs[4]? = some (4, Node.size (edgesOf n))) : StdCut 192 5 [1] [] σ0 S m0 c g :=
  std_cut hpre hS hA hc fun x sz hx => by
    rw [h4] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    exact ⟨rfl, src_block n, by have := size_le (edgesOf n); omega⟩

omit [Host] in
/-- A byte of a new block was the runtime's or not data memory at the entry. -/
theorem new_byte {σ : RtState} {d : MachineData} {p : BitVec 64} {L : Nat}
    (hb : NewBlk σ0 m0 σ d p L) {a : BitVec 64} (ha : InRange p L a) : σ0.own a ∨ Unm m0 a := by
  have := hb.2.1
  unfold NoWrap at this
  unfold InRange at ha
  rw [BitVec.toNat_sub] at ha
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := p) (a := a) (n := L) (by omega) (by omega)
  exact (hb.2.2 j hj).1

omit [Host] in
/-- A node's own block is its first. -/
theorem node_block (t : Node) : (t.addr, Node.size (edgesOf t)) ∈ t.blocks := src_block t

/-- **A cut's node region**: region 5 the node's block, the copy's. -/
theorem node_region {K : Copy} {c : Cut2} {t : Node} (h5 : c.rs[5]? = some (K.a, Node.size (edgesOf t)))
    (h6 : c.rs.length = 6) (ht : t.addr = g K.a) {xs : List (BitVec 64 × Nat)} {d : MachineData} :
    (∀ r, 5 ≤ r → ∀ b sz, (c.envAt k g d).regions[r]? = some (b, sz) → r = 5 ∧ b = t.addr ∧
      sz = Node.size (edgesOf t)) ∧
    ∀ r, 5 ≤ r → ∀ b sz, (c.envAt k g d).regions[r]? = some (b, sz) → ∀ j < sz,
      InRegions (xs ++ t.blocks) (b + BitVec.ofNat 64 j) := by
  have hreg : ∀ r, 5 ≤ r → ∀ b sz, (c.envAt k g d).regions[r]? = some (b, sz) → r = 5 ∧ b = t.addr ∧
      sz = Node.size (edgesOf t) := fun r hr b sz hb => by
    have : r < 6 := by have := regions_lt (B := c.toCut) (g' := g) hb; omega
    obtain rfl : r = 5 := by omega
    have hb' : (c.regions g)[5]? = some (b, sz) := hb
    rw [Cut.regions_get, h5] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    exact ⟨rfl, hb'.1.symm.trans ht.symm, hb'.2.symm⟩
  refine ⟨hreg, fun r hr b sz hb j hj => ?_⟩
  obtain ⟨-, rfl, rfl⟩ := hreg r hr b sz hb
  exact inRegions_right ⟨_, node_block t, inRange_add hj⟩

/-- The ghosts after a key's `malloc`, but the key's (22, 23, 24) and its buffer's (`b`), are the
cut's. -/
theorem gC_other {i b j : Nat} {env : Env} {d2 : MachineData} (hb : j ≠ b) (h22 : j ≠ 22) (h23 : j ≠ 23)
    (h24 : j ≠ 24) : gC (σk i) [(.rax, b)] [] env d2 j = env.vars j := by
  have e1 : (b == j) = false := by simpa using Ne.symm hb
  have e2 : (j == 22) = false := by simpa using h22
  have e3 : (j == 23) = false := by simpa using h23
  have e4 : (j == 24) = false := by simpa using h24
  simp [gC, sv, σk, e1, e2, e3, e4, List.lookup]
  rfl

/-- A ghost after a key's `malloc` that `σk` gives. -/
theorem gC_key {i b j : Nat} {env : Env} {d2 : MachineData} (hb : j ≠ b) :
    gC (σk i) [(.rax, b)] [] env d2 j = (sv (σk i) j).eval env := by
  have e1 : (b == j) = false := by simpa using Ne.symm hb
  simp only [gC, List.find?_cons, List.find?_nil, e1]

/-- **A key's `malloc`**, from a cut `A` of either loop to `B`: the key's buffer, or a null one. -/
theorem key_malloc (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S) (hpre : ClonePre rt S σ0 h par n m0)
    {K : Copy} (hb22 : K.b ≠ 22) (hb23 : K.b ≠ 23) (hb24 : K.b ≠ 24) (ha : K.a ≠ K.b)
    (ha22 : K.a ≠ 22) (ha23 : K.a ≠ 23) (ha24 : K.a ≠ 24)
    {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) (hc : Std0 A = true)
    (h4 : A.rs[4]? = some (4, Node.size (edgesOf n))) (h6 : A.rs.length = 6) {t : Node}
    (h5 : A.rs[5]? = some (K.a, Node.size (edgesOf t))) (hB6 : B.rs.length = 6) (hal : B.aliases = [])
    (hbd : B.bounds = []) (hdf : st.data.df = false) {σ : RtState}
    (ht : t.addr = g K.a) (hB : Built rt σ0 m0 σ st.data K.ht t [])
    (hC : ∀ g', (∀ j, j ≠ K.b → j ≠ 22 → j ≠ 23 → j ≠ 24 → g' j = g j) → K.C g' t)
    {i : Nat} (hi : i < (keysOf n).length) (hL0 : (keysOf n)[i].2.1.length ≠ 0)
    {S2 : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S2 st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "malloc" B.i)) {lim2 : List (Nat × Nat × Nat)}
    (ok2 : callOk2 (σk i) [(.rax, K.b)] [] A B 6 S2 lim2 [] [] = true)
    (cov2 : (A.dirty ++ lim2 ++ []).all (covered (σk i) (exOf [(.rax, K.b)] []) A B) = true)
    (hw2 : writesWithin S2 lim2 = true) (hl2 : LimFR lim2 = true) (wk2 : WriteOk 5 [1] A lim2 = true)
    (rsp2 : S2.reg .rsp = some (.ptr 0 0))
    (rdi2 : S2.reg .rdi = some (.bin .mul .W64 (.load 4 (24 + 24 * i) 8) (.lit 8))) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) B
      (Pk K rt σ0 m0 n i) g' st2 (rtRel σ0.own)) st' := by
  have hS : 192 ≤ S := by omega
  have hC0 := ctx hpre hS
  obtain ⟨l16, l24, -, -, hle, h63⟩ := src_loads hpre hS hA hc h4 hi
  have hL64 : (keysOf n)[i].2.1.length < 2 ^ 64 := by omega
  have e24 : ((Sym.load 4 (24 + 24 * i) 8).eval (A.envAt k g st.data)).toNat =
      (keysOf n)[i].2.1.length := by
    show ((A.envAt k g st.data).load 4 (24 + 24 * i) 8).toNat = _
    rw [l24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64]
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hstd := src_std hpre hS hA hc h4
  obtain ⟨hreg5, hblk5⟩ := node_region (k := k) (xs := []) (d := st.data) h5 h6 ht
  obtain ⟨hlive5, hnb5⟩ := built_live hB (List.mem_append_right _ (node_block t))
  have hrt1 : RtOk rt σ0 m0 σ st'.data := rtOk_leaf hC0 hA hstd hm hw2 wk2 hB.1 fun r hr b sz hb => by
    obtain ⟨-, rfl, rfl⟩ := hreg5 r hr b sz hb
    exact Term.blk_ok hB.1 (by have := size_le (edgesOf t); omega) hlive5 hnb5
  have hB1 : Built rt σ0 m0 σ st'.data K.ht t [] :=
    hB.frame hrt1 hk1' (hm.sameOutside_within hA.wf hw2) fun q hq hin =>
      not_built hB (lim_not_built hpre hS hA hc hl2 hq).1 (lim_not_built hpre hS hA hc hl2 hq).2
        (inRegions_right hin)
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ rsp2]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstd.frame']
    exact BitVec.add_zero _
  have hmul : (BinOp.apply .mul .W64 ((A.envAt k g st.data).load 4 (24 + 24 * i) 8)
      (BitVec.ofNat 64 8)).toNat = 8 * (keysOf n)[i].2.1.length := by
    rw [l24, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (show (keysOf n)[i].2.1.length * 8 < 2 ^ 64 by
        have := key_size hpre hi hL0; omega)]
    omega
  have hrdi : (reg st'.data .rdi).toNat = 8 * (keysOf n)[i].2.1.length := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi2]
    exact hmul
  have hPc := callee_rtPre_rt hC0 hSr hrsp hk1 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; omega, (df_leaf hm).trans hdf⟩ rfl
    (σ := σk i) (res := [(.rax, K.b)]) (resM := []) (p := 6) (lim := lim2) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st'.data Sr a ∨ False ∨ (st'.data.dmem.get? a).isNone) ok2 ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hAl⟩, hdf2⟩
  have hpost := hAl.1
  refine ⟨CallEff.of_rt hpost hk1 hB.1.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hC0 hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1' _ (hA.wf.mapped r b sz hr j hj))
      (call_apart hC0 hstd hSr hB hrt1 hrsp hblk5 (fun _ h => h)),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq hB6), (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, K.b)] []) (gC_gok _ _ _ _ _)
      cov2 h)) (fun h => .inr (.inl h)), hdf2, (keysOf n)[i], ?_⟩
  -- the ghosts after the call
  have gb : gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data K.b = reg st2.data .rax := by
    simp only [gC, List.find?_cons, beq_self_eq_true]
  have gres : ∀ j, j ≠ K.b → j ≠ 22 → j ≠ 23 → j ≠ 24 →
      gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data j = g j := fun j h1 h2 h3 h4 =>
    gC_other h1 h2 h3 h4
  have ga : gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data K.a = g K.a :=
    gres _ ha ha22 ha23 ha24
  have g22 : gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data 22 = (keysOf n)[i].1.ptr := by
    rw [gC_key (Ne.symm hb22)]
    exact l16
  have g23 : (gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data 23).toNat =
      (keysOf n)[i].2.1.length := by
    rw [gC_key (Ne.symm hb23)]
    exact e24
  have g24 : (gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data 24).toNat =
      8 * (keysOf n)[i].2.1.length := by
    rw [gC_key (Ne.symm hb24)]
    exact hmul
  have hCt' := hC _ gres
  have hkey : (keysOf n)[i]? = some (keysOf n)[i] := List.getElem?_eq_getElem hi
  generalize gC (σk i) [(.rax, K.b)] [] (A.envAt k g st.data) st2.data = G at gb ga g22 g23 g24 hCt' ⊢
  have hown1 : ∀ a, σ1.own a → σ.own a ∨ (st'.data.dmem.get? a).isNone := fun a h =>
    (hpost.owns a h).elim .inl fun h => h.elim .inr False.elim
  have hR : ∀ q, (σ.own q ∨ scratch st'.data Sr q ∨ False ∨ (st'.data.dmem.get? q).isNone) →
      ¬InRegions t.blocks q := fun q hq hin => by
    obtain ⟨-, hno, hsome⟩ := built_byte hB1 (inRegions_right (xs := []) hin)
    rcases hq with h | h | h | h
    · exact hno h
    · exact built_not_scratch hC0 hSr hB1 hrsp (inRegions_right hin) h
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hsome; cases hsome
  have hrt2 : RtOk rt σ0 m0 σ1 st2.data := RtOk.of_post_rt hk1 hpost hAl.2.2 hrt1
  rw [hrdi] at hAl
  rcases hAl.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
  · refine .inl ⟨by rw [gb]; exact h0, hkey, g22, g23, g24, by omega, σ1, t, hCt', by rw [ga, ht], ?_⟩
    have := built_call hB1 hrt2 hpost.keep hown1 hpost.frame hR (ns := []) (by rw [hl]; exact List.Perm.refl _)
      (fun b hb => by cases hb)
    simpa using this
  · have hnew : NewBlk σ0 m0 σ1 st2.data (reg st2.data .rax) (8 * (keysOf n)[i].2.1.length) :=
      ⟨hH.1, hH.2.1, fun j hj => ⟨((hH.2.2 j hj).1.elim (fun h => hB.1.2 _ h)
        fun h => h.elim (fun h => hk1.isNoneRt h) False.elim), (hH.2.2 j hj).2.1⟩⟩
    refine .inr ⟨by rw [gb]; exact h0,
        by rw [gb]; exact hal8 3 (by decide) (by rw [show (2 : Nat) ^ 3 = 8 from rfl]; omega),
      hkey, g22, g23, g24, by omega, σ1, t, hCt', by rw [ga, ht], ?_⟩
    rw [gb]
    have := built_call hB1 hrt2 hpost.keep hown1 hpost.frame hR
      (ns := [(reg st2.data .rax, 8 * (keysOf n)[i].2.1.length)]) (List.Perm.of_eq hl)
      (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hnew)
    simpa using this

/-- `KeyAt` in memory where the copy is kept. -/
theorem KeyAt.mono {K : Copy} {key : Buf × List Nat × E} {xs : List (BitVec 64 × Nat)}
    {d d' : MachineData} {i : Nat} (hk : KeyAt K rt σ0 m0 n i g d key xs)
    (hB : ∀ σ t, Built rt σ0 m0 σ d K.ht t xs → Built rt σ0 m0 σ d' K.ht t xs) :
    KeyAt K rt σ0 m0 n i g d' key xs := by
  obtain ⟨h1, h2, h3, h4, h5, σ, t, hc, ht, hb⟩ := hk
  exact ⟨h1, h2, h3, h4, h5, σ, t, hc, ht, hB σ _ hb⟩

/-- **After a key's `malloc`**: a null buffer stops at `handle_error`; else `B`. -/
theorem key_null (hp : Placed code k) {K : Copy} {A B : Cut2} {i ret : Nat} {S0 S1 : SState}
    (hw : run code jt cuts A.i A.S = some
      [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0), true)], S0,
          .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" ret⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0), false)], S1, .at B.i⟩])
    (hret : A.ret = ret) (hB6 : B.rs.length = 6) (hal : B.aliases = []) (hbd : B.bounds = [])
        (ok1 : edgeOk2 [] A B 6 S1 [] = true) (hw1 : writesWithin S1 [] = true)
    (cov1 : (A.dirty ++ []).all (covered [] [] A B) = true) {Q : MachineState → Prop}
    (hQ : ∀ st, AtStop st → Q st)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) A (Pk K rt σ0 m0 n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Q st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) B (Pq K rt σ0 m0 n i) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, key, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨by rw [← hret]; rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hQ _ (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · have h0 : g K.b ≠ 0 := fun h => by
      have := (zero_test (.var K.b) hc.1).mpr h
      cases this
    obtain ⟨-, h8, hK⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf hw1) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next (B := B) hm hpc ok1 (fresh2_none (Nat.le_of_eq hB6))
      (fun q hq => by rw [hal] at hq; cases hq) (fun q hq => by rw [hbd] at hq; cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov1 h)) .inr)
      ⟨(df_leaf hm).trans hdf, key, h0, h8, hK.mono fun σ t hb =>
        hb.frame (hb.1.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ _ _ _ h => h)) hk (R := fun _ => False) (fun a _ => hsame a) fun _ h => h.elim⟩⟩)

theorem key_copy (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) {K : Copy} {A B : Cut2} {i : Nat} {S0 : SState}
    (hw : run code jt cuts A.i A.S = some [⟨[], S0, .call "memcpy" B.i⟩]) (hret : A.ret = B.i)
    (hc : Std0 A = true) (h4 : A.rs[4]? = some (4, Node.size (edgesOf n))) (h6 : A.rs.length = 6)
    (hB6 : B.rs.length = 6) (hal : B.aliases = []) (hbd : B.bounds = [])
    (h5 : ∀ g t, K.C g t → A.rs[5]? = some (K.a, Node.size (edgesOf t)))
    {lim : List (Nat × Nat × Nat)} (hw0 : writesWithin S0 lim = true)
    (hl : LimFR lim = true) (wk : WriteOk 5 [1] A lim = true) (lo : LimOk A lim = true)
    (ok : callOk2 [] [] [] A B 6 S0 lim [] [] = true)
    (cov : (A.dirty ++ lim ++ []).all (covered [] (exOf [] []) A B) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0)) (rdi0 : S0.reg .rdi = some (.var K.b))
    (rsi0 : S0.reg .rsi = some (.var 22)) (rdx0 : S0.reg .rdx = some (.var 24))
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) A (Pq K rt σ0 m0 n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) B (Pc K rt σ0 m0 n i) g' st' (rtRel σ0.own)) st := by
  have hS : 192 ≤ S := by omega
  have hC := ctx hpre hS
  have hstd := src_std hpre hS hA hc h4
  obtain ⟨hdf, key, h0, h8, hkey, h22, h23, h24, hL, σ, t, hCt, ht, hB⟩ := hA.p
  obtain ⟨hreg5, -⟩ := node_region (k := k) (xs := []) (d := st.data) (h5 g t hCt) h6 ht
  set L := key.2.1.length with hLdef
  have hik : i < (keysOf n).length := (List.getElem?_eq_some_iff.mp hkey).1
  have hkk : (keysOf n)[i] = key := (List.getElem?_eq_some_iff.mp hkey).2
  have hsrc := src_at hpre hS hA hc
  obtain ⟨⟨⟨-, -, -, hle, h63, hp0, -⟩, hxs⟩, -⟩ := src_key (pre_parts hpre).2.2.2.2.2.1 hik
  rw [hkk] at hle h63 hp0 hxs
  -- the source's buffer: a block of the source, the function's to read
  have hcap : key.1.cap ≠ 0 := by omega
  have hkb : (key.1.ptr, 8 * key.1.cap) ∈ n.blocks := by
    have := key_mem hik (by rw [hkk]; exact hcap)
    rwa [hkk] at this
  have hsb : ∀ j < 8 * L, Mine [] σ0 S m0 (key.1.ptr + BitVec.ofNat 64 j) := fun j hj =>
    src_mine hpre hS hkb (by dsimp only; omega)
  have hsnw : NoWrap key.1.ptr (8 * L) := by
    have := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ hkb)).1.1
    unfold NoWrap at this ⊢
    dsimp only at this
    omega
  -- the new buffer: a spare block
  have hxin : (g K.b, 8 * L) ∈ [(g K.b, 8 * L)] ++ t.blocks := List.mem_cons_self
  obtain ⟨hlive, hnb⟩ := built_live hB hxin
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨by rw [← hret]; rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1' : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hlive5, hnb5⟩ := built_live hB (List.mem_append_right _ (node_block t))
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw0 wk hB.1 fun r hr b sz hb => by
    obtain ⟨-, rfl, rfl⟩ := hreg5 r hr b sz hb
    exact Term.blk_ok hB.1 (by have := size_le (edgesOf t); omega) hlive5 hnb5
  have hB1 : Built rt σ0 m0 σ st1.data K.ht t [(g K.b, 8 * L)] :=
    hB.frame hrt1 hk1' (hm.sameOutside_within hA.wf hw0) fun q hq hin =>
      not_built hB (lim_not_built hpre hS hA hc hl hq).1 (lim_not_built hpre hS hA hc hl hq).2
        (inRegions_right hin)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp0]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstd.frame']
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = g K.b := hm.regs .rdi _ rdi0
  have hrsi : reg st1.data .rsi = key.1.ptr := (hm.regs .rsi _ rsi0).trans h22
  have hrdx : (reg st1.data .rdx).toNat = 8 * L :=
      by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]; exact h24
  -- the source's buffer at the call
  have hsrc1 : ∀ j < 8 * L, st1.data.dmem.get? (key.1.ptr + BitVec.ofNat 64 j) =
      m0.dmem.get? (key.1.ptr + BitVec.ofNat 64 j) := fun j hj =>
    mine_leaf hC hA (std0_dirty hc) hm hw0 lo (hsb j hj)
  have hnew1 := hnb.kept hk1'
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨?_, callee_stackOk_rt hC hSr hrsp hk1, (df_leaf hm).trans hdf⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨callee_stackOk_rt hC (by omega) hrsp hk1, hnew1.1, fun j hj => by rw [hsrc1 j hj]; exact (hsb j hj).1,
      hnew1.2.1, hsnw, apart_of_new (by omega) (fun j hj => (hnew1.2.2 j hj).1) (by omega)
        fun j hj => ⟨(hsb j hj).1, (hsb j hj).2.1⟩, ?_⟩
    rw [hrsp]
    exact apart_of_new (by omega) (fun j hj => (hnew1.2.2 j hj).1) (by decide) fun j hj =>
      ⟨(frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).1,
        (frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).2.1⟩
  -- the copy's blocks and the new buffer are apart
  have hok1 := built_ok hB1
  have hap : ∀ b ∈ t.blocks, Apart (g K.b) (8 * L) b.1 b.2 := fun b hb =>
    (List.pairwise_cons.mp hok1.1).1 b hb
  have hnwx : NoWrap (g K.b) (8 * L) := hok1.2 _ List.mem_cons_self
  have hblk5 : ∀ r, 5 ≤ r → ∀ b sz, (A.envAt k g st.data).regions[r]? = some (b, sz) → ∀ j < sz,
      InRegions ([(g K.b, 8 * L)] ++ t.blocks) (b + BitVec.ofNat 64 j) :=
    fun r hr b sz hb j hj => by
      obtain ⟨-, rfl, rfl⟩ := hreg5 r hr b sz hb
      exact inRegions_right ⟨_, node_block t, inRange_add hj⟩
  have hnotx : ∀ q, InRange (g K.b) (8 * L) q → ¬InRegions t.blocks q :=
    fun q hq ⟨b, hb, hr⟩ => not_apart_of hq hr hnwx (hok1.2 b (List.mem_append_right _ hb)) (hap b hb)
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (σ := []) (res := []) (resM := []) (p := 6)
    (lim := lim) (clim := []) (cp := []) (Rc := fun a => scratch st1.data Sr a ∨ InRange (g K.b) (8 * L) a)
    ok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨⟨dd, ⟨_, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside st1.data.dmem st2.data.dmem
      (fun a => scratch st1.data Sr a ∨ InRange (g K.b) (8 * L) a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hhk : HoleKept st1.data st2.data := HoleKept.of_sameOutside hfr fun a ha => ha.elim
    (fun hs => hk1.getRt (stack_ok hC (callee_out hC hSr hrsp hs).2.2).2
      (stack_ok hC (callee_out hC hSr hrsp hs).2.2).1) fun hr => hnew1.1.isSome_of_inRange hr
  have hrt2 : RtOk rt σ0 m0 σ st2.data := hrt1.frame hfr hkept hhk
    (fun a ha ho => ha.elim
      (fun hs => by
        obtain ⟨hm', hn'⟩ := stack_ok hC (callee_out hC hSr hrsp hs).2.2
        rcases hrt1.2 a ho with h | h
        · exact hn' h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm')
      fun hr => by
        unfold InRange at hr
        rw [BitVec.toNat_sub] at hr
        have := hnwx
        unfold NoWrap at this
        obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g K.b) (a := a) (n := 8 * L) (by omega) (by omega)
        exact (hnew1.2.2 j hj).2 ho)
    (fun l hl t ht hr => hr.elim
      (fun hs => hC.pre.2.2.2.2.2 l hl t ht (callee_out hC hSr hrsp hs).2.2)
      fun hr => (Term.blk_ok hrt1 (by omega) hlive hnew1).2.1 l hl t ht hr)
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha),
      fun a ha => ha.elim (fun h => .inl (callee_out hC hSr hrsp h).1)
        fun h => (new_byte hnew1 h).elim (fun h => .inl (.inl h)) .inr,
      fun r b sz hr j hj hrc => ?_, hkept.toRel, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq hB6), (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) cov h))
      (fun h => .inr (.inl h)),
    hdf2, key, h0, h8, ⟨hkey, h22, h23, h24, hL, σ, t, hCt, ht,
      hB1.frame hrt2 hkept hfr fun q hq hin => hq.elim
        (fun hs => built_not_scratch hC hSr hB1 hrsp (inRegions_right hin) hs) fun hx => hnotx q hx hin⟩,
    ?_⟩
  · rcases hrc with h | h
    · exact call_apart hC hstd hSr hB1 hrt1 hrsp hblk5 (G := fun _ => False) (fun _ h => h) r b sz hr j hj
        (.inr (.inl h))
    · rcases Nat.lt_or_ge r 5 with h5 | h5
      · obtain ⟨-, hok⟩ := hstd.ok hC h5 hr
        rcases new_byte hnew1 h with h' | h'
        · exact (hok j hj).2 h'
        · have := (hok j hj).1
          unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
      · obtain ⟨-, rfl, rfl⟩ := hreg5 r h5 b sz hr
        exact hnotx _ h ⟨_, node_block t, inRange_add hj⟩
  · -- the buffer holds the key
    have hs1 : ∀ j (hj : j < key.2.1.length), UsizeAt st1.data.dmem (off key.1.ptr (8 * j)) key.2.1[j] :=
      fun j hj => UsizeAt.of_eq (hxs j hj) fun u hu => by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hsrc1 _ (by omega)
    intro j hj
    refine UsizeAt.of_eq (usizes_copy hs1 hby j hj) fun u hu => hsd _ fun hs => ?_
    refine built_not_scratch hC hSr hB1 hrsp (a := off (g K.b) (8 * j) + BitVec.ofNat 64 u) ?_ hs
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRegions_left ⟨_, List.mem_cons_self, inRange_add (by omega)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
