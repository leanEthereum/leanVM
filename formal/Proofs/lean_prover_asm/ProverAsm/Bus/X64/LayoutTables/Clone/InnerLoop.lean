module

public import ProverAsm.Bus.X64.LayoutTables.Clone.InnerStart

/-!
# `clone_subtree`: the internal loop

At `il i` key `i` is copied (an empty one with the buffer `8`, else by `malloc` and `memcpy` as
in the leaf loop): `Piv` at `iv i`. Child `i + 1`'s clone by the contract (`iv_gen`), its root a
region (`ir2_gen`): `Pch`. `iy_gen` appends the key, the value and the clone (`push_inner`), the
clone's parent link the node, then key `i + 1` or the return.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_word)
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-- At `iv i`: key `i`'s copy, its length (23) and buffer (32), the node so far. -/
def Piv [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ key, (keysOf n)[i]? = some key ∧ (g 23).toNat = key.2.1.length ∧
    g 32 ≠ 0 ∧ (g 32).toNat % 8 = 0 ∧ key.2.1.length < 2 ^ 63 ∧
    (∀ j (hj : j < key.2.1.length), UsizeAt d.dmem (off (g 32) (8 * j)) key.2.1[j]) ∧
    ∃ σ t, (innerK h n i).C g t ∧ t.addr = g 29 ∧
      Built rt σ0 m0 σ d h t ((⟨key.2.1.length, g 32⟩ : Buf).block 8)

/-- The ghosts after child `i + 1`'s clone: key `i`'s value's words (36, 37, 38). -/
def σv (i : Nat) : List (Nat × Sym) := [(36, srcVal i 0), (37, srcVal i 1), (38, srcVal i 2)]

/-- After child `i + 1`'s clone `c`: its root (33), height (34) and count (35), key `i`'s copy and
value; the node so far, the clone's blocks spare. -/
def Pch [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ key c e, (keysOf n)[i]? = some key ∧ (g 23).toNat = key.2.1.length ∧
    g 32 ≠ 0 ∧ (g 32).toNat % 8 = 0 ∧ key.2.1.length < 2 ^ 63 ∧
    (∀ j (hj : j < key.2.1.length), UsizeAt d.dmem (off (g 32) (8 * j)) key.2.1[j]) ∧
    (∀ j : Fin 3, g (36 + j.val) = BitVec.ofNat 64 (key.2.2.limb j).lane.toNat) ∧
    (edgesOf n)[i + 1]? = some e ∧ c.entries = e.entries ∧ g 33 = c.addr ∧ (g 34).toNat = h - 1 ∧
    (g 35).toNat = count e ∧ NodeAt d.dmem (h - 1) none c ∧ ∃ σ t, (innerK h n i).C g t ∧
      t.addr = g 29 ∧ Built rt σ0 m0 σ d h t ((⟨key.2.1.length, g 32⟩ : Buf).block 8 ++ c.blocks)

/-- The ghosts at `iv i` after an empty key: its length (23), the buffer `8` (32). -/
def σe (i : Nat) : List (Nat × Sym) := [(23, .load 4 (24 + 24 * i) 8), (32, .lit 8)]

/-- An internal node's append of key `i` and child `i + 1`'s ranges: on the frame, the result, the
node (region 5) in the append's ranges, the clone's parent link (region 6). -/
def LimInner (i : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 192)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (q.1 == 5 && decide (q.2.1 ≤ q.2.2) && decide (q.2.2 ≤ 640) &&
      [(538, 2), (8 + 24 * i, 24), (272 + 24 * i, 24), (552 + 8 * i, 8)].contains (q.2.1, q.2.2 - q.2.1)) ||
    q == (6, 0, 8) || q == (6, 536, 538)

/-- The links a leaf wrote: edge `i + 1` of the node (region 5) the clone (region 6), the clone's
parent the node at index `i + 1`. -/
def LinkOk (i : Nat) (Sy : SState) : Bool :=
  ((List.range 8).all fun t => findWrite 5 (552 + 8 * i + t) Sy.mem == some (.ptr 6 0, t) &&
    findWrite 6 (0 + t) Sy.mem == some (.ptr 5 0, t)) &&
  (List.range 2).all fun t => findWrite 6 (536 + t) Sy.mem == some (.lit (i + 1), t)

/-- The value's ghosts at `iy`. -/
def ivVal (j : Nat) : Sym := .var (36 + j)

/-- The count after the append at `il (i + 1)`. -/
def σy : List (Nat × Sym) := [(30, .bin .add .W64 (.bin .add .W64 (.var 35) (.var 30)) (.lit 1))]

/-- The node of the internal loop is an internal node's block. -/
theorem innerK_size {h : Nat} {n : Node} {i : Nat} {g : Nat → BitVec 64} {t : Node}
    (hC : (innerK h n i).C g t) (hes : 0 < (edgesOf n).length) : Node.size (edgesOf t) = 640 := by
  obtain ⟨-, -, -, -, ks, cs, rfl, -, hcs, -⟩ := hC
  have := congrArg List.length hcs
  simp only [List.length_map, List.length_take] at this
  have hne : cs ≠ [] := fun h0 => by subst h0; simp at this; omega
  simp [edgesOf, Node.size, hne]

/-- The ghosts the node keeps agree: the node is still `innerK`'s. -/
theorem innerK_congr {h : Nat} {n : Node} {i : Nat} {g g' : Nat → BitVec 64} {t : Node}
    (hg : ∀ j, j = 26 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 → g' j = g j) (hC : (innerK h n i).C g t) :
    (innerK h n i).C g' t := by
  obtain ⟨hh, h26, h28, h31, ks, cs, ht, hks, hcs, h30⟩ := hC
  refine ⟨hh, ?_, ?_, ?_, ks, cs, ?_, hks, hcs, ?_⟩
  · rw [hg 26 (by simp)]; exact h26
  · rw [hg 28 (by simp)]; exact h28
  · rw [hg 31 (by simp)]; exact h31
  · rw [hg 29 (by simp)]; exact ht
  · rw [hg 30 (by simp)]; exact h30

/-- A byte of a key's buffer is its block's. -/
theorem inRegions_block {L : Nat} {p q : BitVec 64} (h : InRange p (8 * L) q) :
    InRegions ((⟨L, p⟩ : Buf).block 8) q := by
  by_cases hL : L = 0
  · subst hL; unfold InRange at h; omega
  · exact ⟨(p, 8 * L), by simp [Buf.block, hL, Nat.mul_comm], h⟩

/-- A buffer's words outside a step's writes. -/
theorem buf_keep {d d' : DataMem} {p : BitVec 64} {xs : List Nat}
    (hbuf : ∀ j (hj : j < xs.length), UsizeAt d (off p (8 * j)) xs[j]) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬InRange p (8 * xs.length) q) :
    ∀ j (hj : j < xs.length), UsizeAt d' (off p (8 * j)) xs[j] := by
  intro j hj
  refine UsizeAt.of_eq (hbuf j hj) fun u hu => hs _ fun hq => hR _ hq ?_
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by omega)

/-- The entries of a copy over the source's first keys and children count no more than the
source's. -/
theorem count_take {a a' : BitVec 64} {ks keys : List (Buf × List Nat × E)} {cs es : List Node}
    {p : Nat} (hk : ks.length ≤ keys.length) (hc : cs.map Node.entries = (es.take p).map Node.entries) :
    count (.mk a' ks cs) ≤ count (.mk a keys es) := by
  rw [count_mk, count_mk]
  have hcs : cs.map count = (es.map count).take p := by
    show cs.map (fun c => c.entries.length) = (es.map (fun c => c.entries.length)).take p
    have := congrArg (List.map List.length) hc
    simpa [List.map_map, Function.comp_def, List.map_take] using this
  rw [hcs]
  have := List.sum_append (l₁ := (es.map count).take p) (l₂ := (es.map count).drop p)
  rw [List.take_append_drop] at this
  omega

theorem linkOk_at {i : Nat} {Sy : SState} (h : LinkOk i Sy = true) :
    (∀ t < 8, findWrite 5 (552 + 8 * i + t) Sy.mem = some (.ptr 6 0, t)) ∧
    (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.ptr 5 0, t)) ∧
    ∀ t < 2, findWrite 6 (536 + t) Sy.mem = some (.lit (i + 1), t) := by
  simp only [LinkOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨fun t ht => (h.1 t ht).1, fun t ht => (h.1 t ht).2, h.2⟩

theorem add3_toNat {x y : BitVec 64} (h : x.toNat + y.toNat + 1 < 2 ^ 64) :
    (BinOp.apply .add .W64 (BinOp.apply .add .W64 x y) (BitVec.ofNat 64 1)).toNat = x.toNat + y.toNat + 1 := by
  rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq,
    BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by norm_num : 1 < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem node_eta (n : Node) : n = .mk n.addr (keysOf n) (edgesOf n) := by
  cases n; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The copy across a leaf** that writes the frame and the result, its regions from `5` on in
blocks of the copy or the spare ones. -/
theorem built_leaf (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) (hc : Std0 A = true)
    (h4 : A.rs[4]? = some (4, Node.size (edgesOf n))) {σ : RtState} {ht : Nat} {t : Node}
    {xs : List (BitVec 64 × Nat)} (hB : Built rt σ0 m0 σ st.data ht t xs)
    (hblk : ∀ r, 5 ≤ r → ∀ b sz, (A.envAt k g st.data).regions[r]? = some (b, sz) →
      ∃ b' ∈ xs ++ t.blocks, b'.1 = b ∧ sz ≤ b'.2)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimFR lim = true)
    (wk : WriteOk 5 [1] A lim = true) :
    Built rt σ0 m0 σ st'.data ht t xs := by
  have hC := ctx hpre hS
  have hstdc := src_std hpre hS hA hc h4
  have hrt1 := rtOk_leaf hC hA hstdc hm hw wk hB.1 fun r hr b sz hb => by
    obtain ⟨b', hb', rfl, hle⟩ := hblk r hr b sz hb
    obtain ⟨hlive, hnb⟩ := built_live hB hb'
    have hnw : NoWrap b'.1 b'.2 := hnb.2.1
    unfold NoWrap at hnw
    have h0 : b'.1.toNat ≠ 0 := fun h0 =>
      (hB.1.1.2.1.2.2 b' hlive).2.2.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
    obtain ⟨-, hga, hno⟩ := Term.blk_ok hB.1 (by omega) hlive hnb
    exact ⟨by omega, fun l hl t ht hin => hga l hl t ht (inRange_sub (o := 0) (by simpa using hin)
      (by omega) (by omega)), fun i hi => hno i (by omega)⟩
  exact hB.frame hrt1 (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun q hq hin =>
    not_built hB (lim_not_built hpre hS hA hc hl hq).1 (lim_not_built hpre hS hA hc hl hq).2
      (inRegions_right hin)


/-- The node's block, the cut's region `5`, is the copy's. -/
theorem node_blk {A : Cut2} (h5 : A.rs[5]? = some (29, 640)) (h6 : A.rs.length = 6) {d : MachineData}
    {t : Node} (ht : t.addr = g 29) (hsz : Node.size (edgesOf t) = 640) {xs : List (BitVec 64 × Nat)} :
    ∀ r, 5 ≤ r → ∀ b sz, (A.envAt k g d).regions[r]? = some (b, sz) →
      ∃ b' ∈ xs ++ t.blocks, b'.1 = b ∧ sz ≤ b'.2 := fun r hr b sz hb => by
  have : r < 6 := by have := regions_lt (B := A.toCut) (g' := g) hb; omega
  obtain rfl : r = 5 := by omega
  have h5' : (A.envAt k g d).regions[5]? = some (g 29, 640) := by
    show (A.regions g)[5]? = _
    rw [Cut.regions_get, h5]; rfl
  rw [h5', Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨_, List.mem_append_right _ (node_block t), ht, by rw [hsz]⟩

/-- **The loop at key `i`**: an empty key's copy (the buffer `8`), or the key's `malloc`. -/
theorem il_gen (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) {i : Nat} {S0 S1 : SState}
    (hw : run code jt cuts (il i).i (il i).S = some [⟨[(cZ i, true)], S0, .at 73⟩,
      ⟨[(cZ i, false)], S1, .call "malloc" 60⟩])
    (hc : Std0 (il i) = true) (hcv : Std0 (iv i) = true) {lim0 lim1 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 (σe i) (il i) (iv i) 6 S0 lim0 = true)
    (cov0 : ((il i).dirty ++ lim0).all (covered (σe i) [] (il i) (iv i)) = true)
    (hw0 : writesWithin S0 lim0 = true) (hl0 : LimFR lim0 = true) (wk0 : WriteOk 5 [1] (il i) lim0 = true)
    (ok1 : callOk2 (σk i) [(.rax, 32)] [] (il i) (ik i) 6 S1 lim1 [] [] = true)
    (cov1 : ((il i).dirty ++ lim1 ++ []).all (covered (σk i) (exOf [(.rax, 32)] []) (il i) (ik i)) = true)
    (hw1 : writesWithin S1 lim1 = true) (hl1 : LimFR lim1 = true) (wk1 : WriteOk 5 [1] (il i) lim1 = true)
    (rsp1 : S1.reg .rsp = some (.ptr 0 0))
    (rdi1 : S1.reg .rdi = some (.bin .mul .W64 (.load 4 (24 + 24 * i) 8) (.lit 8)))
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il i) (Pil rt σ0 m0 h n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv i) (Piv rt σ0 m0 h n i) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ik i) (Pk (innerK h n i) rt σ0 m0 n i) g' st'
          (rtRel σ0.own)) st := by
  have hS : 192 ≤ S := by omega
  obtain ⟨hdf, hi, σ, t, hCt, ht, hB⟩ := hA.p
  have hh := hCt.1
  have hsrcN := (pre_parts hpre).2.2.2.2.2.1
  have hes := (nodeAt_child hsrcN hh).1
  have hsz := innerK_size hCt (by omega)
  have h4 : (il i).rs[4]? = some (4, Node.size (edgesOf n)) := by rw [size_inner hsrcN hh]; rfl
  obtain ⟨-, l24, -, -, hle, h63⟩ := src_loads hpre hS hA hc h4 hi
  have hL64 : (keysOf n)[i].2.1.length < 2 ^ 64 := by omega
  have cz : (cZ i).eval ((il i).envAt k g st.data) = decide ((keysOf n)[i].2.1.length = 0) :=
    cond_zero_load hL64 l24
  have hblk := node_blk (A := il i) (k := k) (d := st.data) (xs := []) rfl rfl ht hsz
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- an empty key
    have hL0 : (keysOf n)[i].2.1.length = 0 := by
      have : (cZ i).eval ((il i).envAt k g st.data) = true := hcd.1; rw [cz] at this; simpa using this
    have hB' := built_leaf hpre hS hA hc h4 hB hblk hm hw0 hl0 wk0
    refine .done _ (.inl ⟨_, hA.next (B := iv i) hm hpc ok0 (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (align_ok hpre hS hcv (base0 hA hc).1)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov0 h)) .inr)
      ⟨(df_leaf hm).trans hdf, (keysOf n)[i], List.getElem?_eq_getElem hi, ?_, ?_, ?_, by omega,
        fun j hj => absurd hj (by omega), σ, t,
        innerK_congr (fun j hj => by rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl) hCt, ht, ?_⟩⟩)
    · show (((il i).envAt k g st.data).load 4 (24 + 24 * i) 8).toNat = _
      rw [l24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64]
    · show BitVec.ofNat 64 8 ≠ 0; decide
    · show (BitVec.ofNat 64 8).toNat % 8 = 0; decide
    · rw [hL0]; simpa [Buf.block] using hB'
  · -- a key with bytes: its `malloc`
    have hL0 : (keysOf n)[i].2.1.length ≠ 0 := by
      have : (cZ i).eval ((il i).envAt k g st.data) = false := hcd.1; rw [cz] at this; simpa using this
    refine Eventually.mono (key_malloc (K := innerK h n i) (A := il i) (B := ik i) (t := t)
      hmal hSr hpre (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      hA hc h4 rfl (by rw [hsz]; rfl) rfl rfl rfl hdf ht hB
      (fun g' hg => innerK_congr (fun j hj => by
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hg _ (by simp) (by simp) (by simp) (by simp))
        hCt)
      hi hL0 hm hpc ok1 cov1 hw1 hl1 wk1 rsp1 rdi1) fun st2 h => .inr h

/-- **After the key's `memcpy`**: `iv i`. -/
theorem ic_gen (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {i : Nat}
    {S0 : SState} (hw : run code jt cuts (ic i).i (ic i).S = some [⟨[], S0, .at 73⟩])
    (hc : Std0 (ic i) = true) (hcv : Std0 (iv i) = true) (ok0 : edgeOk2 [] (ic i) (iv i) 6 S0 [] = true)
    (hw0 : writesWithin S0 [] = true) (cov0 : ((ic i).dirty ++ []).all (covered [] [] (ic i) (iv i)) = true)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ic i) (Pc (innerK h n i) rt σ0 m0 n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv i) (Piv rt σ0 m0 h n i) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, key, h0, h8, ⟨hkey, -, h23, -, hL, σ, t, hCt, ht, hB⟩, hbuf⟩ := hA.p
  change Built rt σ0 m0 σ st.data h t [(g 32, 8 * key.2.1.length)] at hB
  change g 32 ≠ 0 at h0
  change (g 32).toNat % 8 = 0 at h8
  change ∀ j (hj : j < key.2.1.length), UsizeAt st.data.dmem (off (g 32) (8 * j)) key.2.1[j] at hbuf
  change t.addr = g 29 at ht
  have hik : i < (keysOf n).length := (List.getElem?_eq_some_iff.mp hkey).1
  have hkk : (keysOf n)[i] = key := (List.getElem?_eq_some_iff.mp hkey).2
  have hh := hCt.1
  have hsrcN := (pre_parts hpre).2.2.2.2.2.1
  have hes := (nodeAt_child hsrcN hh).1
  have hsz := innerK_size hCt (by omega)
  have h4 : (ic i).rs[4]? = some (4, Node.size (edgesOf n)) := by rw [size_inner hsrcN hh]; rfl
  obtain ⟨-, -, -, -, hle, h63⟩ := src_loads hpre hS hA hc h4 hik
  rw [hkk] at hle h63
  have hblk := node_blk (A := ic i) (k := k) (d := st.data) (xs := [(g 32, 8 * key.2.1.length)]) rfl rfl ht hsz
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hB' := built_leaf hpre hS hA hc h4 hB hblk hm hw0 rfl rfl
  have hbuf' := buf_keep hbuf (hm.sameOutside_within hA.wf hw0) fun q hq => by obtain ⟨w, hw', -⟩ := hq; cases hw'
  refine .done _ ⟨_, hA.next (B := iv i) hm hpc ok0 (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by cases hq) (align_ok hpre hS hcv (base0 hA hc).1)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov0 h)) .inr)
    ⟨(df_leaf hm).trans hdf, key, hkey, h23, h0, h8, by omega, hbuf', σ, t, hCt, ht, ?_⟩⟩
  change Built rt σ0 m0 σ st'.data h t ((⟨key.2.1.length, g 32⟩ : Buf).block 8)
  rw [show (⟨key.2.1.length, g 32⟩ : Buf).block 8 = [(g 32, 8 * key.2.1.length)] by
    simp [Buf.block, Nat.pos_iff_ne_zero.mp hL, Nat.mul_comm]]
  exact hB'


/-- **Child `i + 1`'s clone** by the contract at the height minus one: a stop, or `ir2 i` with the
clone. -/
theorem iv_gen (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0) {i : Nat} {S0 : SState}
    (hw : run code jt cuts (iv i).i (iv i).S = some [⟨[], S0, .call cloneSubtreeLabel 84⟩])
    (hc : Std0 (iv i) = true) (hcr : Std0 (ir2 i) = true) {lim : List (Nat × Nat × Nat)}
    (hw0 : writesWithin S0 lim = true) (hl : LimFR lim = true) (wk : WriteOk 5 [1] (iv i) lim = true)
    (lo : LimOk (iv i) lim = true)
    (ok : callOk2 (σv i) [] (resC 64 33) (iv i) (ir2 i) 6 S0 lim [(0, 64, 64 + 24)] [] = true)
    (cov : ((iv i).dirty ++ lim ++ [(0, 64, 64 + 24)]).all
      (covered (σv i) (exOf [] (resC 64 33)) (iv i) (ir2 i)) = true)
    (rsp1 : S0.reg .rsp = some (.ptr 0 0)) (rdi1 : S0.reg .rdi = some (.ptr 0 64))
    (rsi1 : S0.reg .rsi = some (.load 4 (544 + 8 * (i + 1)) 8)) (rdx1 : S0.reg .rdx = some (.var 28))
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iv i) (Piv rt σ0 m0 h n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 i) (Pch rt σ0 m0 h n i) g' st' (rtRel σ0.own)) st := by
  have hS : 192 ≤ S := by unfold cloneStack at hSr; omega
  have hC := ctx hpre hS
  obtain ⟨hdf, key, hkey, h23, h0, h8, hL, hbuf, σ, t, hCt, ht, hB⟩ := hA.p
  have hh := hCt.1
  have h28 := hCt.2.2.1
  have hsrcN := (pre_parts hpre).2.2.2.2.2.1
  have hes := (nodeAt_child hsrcN hh).1
  have hik : i < (keysOf n).length := (List.getElem?_eq_some_iff.mp hkey).1
  have hkk : (keysOf n)[i] = key := (List.getElem?_eq_some_iff.mp hkey).2
  have hsz := innerK_size hCt (by omega)
  have h4 : (iv i).rs[4]? = some (4, Node.size (edgesOf n)) := by rw [size_inner hsrcN hh]; rfl
  set xs := (⟨key.2.1.length, g 32⟩ : Buf).block 8 with hxs
  have hblk := node_blk (A := iv i) (k := k) (d := st.data) (xs := xs) rfl rfl ht hsz
  -- the value
  have hval := (src_key (src_at hpre hS hA hc) hik).2
  rw [hkk] at hval
  have hv : ∀ j : Fin 3, (srcVal i j.val).eval ((iv i).envAt k g st.data) =
      BitVec.ofNat 64 (key.2.2.limb j).lane.toNat := fun j => by
    have hlimb := esAt_limb hval j
    rw [← off, off_off] at hlimb
    exact src_word hA hpre h4 hlimb
  have hbufR : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬InRegions (xs ++ t.blocks) q) →
      ∀ q, R q → ¬InRange (g 32) (8 * key.2.1.length) q := fun hR q hq hin => by
    obtain ⟨b, hb, hr⟩ := inRegions_block hin
    exact hR q hq ⟨b, List.mem_append_left _ hb, hr⟩
  have hblk5 : ∀ r, 5 ≤ r → ∀ b sz, ((iv i).envAt k g st.data).regions[r]? = some (b, sz) →
      sz < 2 ^ 64 ∧ GotApart b sz ∧ ∀ j < sz, (σ0.own (b + BitVec.ofNat 64 j) ∨
        Unm m0 (b + BitVec.ofNat 64 j)) ∧ ¬σ.own (b + BitVec.ofNat 64 j) := fun r hr b sz hb => by
    obtain ⟨b', hb', rfl, hle⟩ := hblk r hr b sz hb
    obtain ⟨hlive, hnb⟩ := built_live hB hb'
    have hnw : NoWrap b'.1 b'.2 := hnb.2.1
    unfold NoWrap at hnw
    have h0' : b'.1.toNat ≠ 0 := fun h0' =>
      (hB.1.1.2.1.2.2 b' hlive).2.2.1 (BitVec.eq_of_toNat_eq (by simpa using h0'))
    obtain ⟨-, hga, -⟩ := Term.blk_ok hB.1 (by omega) hlive hnb
    exact ⟨by omega, fun l hl t ht hin => hga l hl t ht (inRange_sub (o := 0) (by simpa using hin)
      (by omega) (by omega)), fun j hj => hnb.2.2 j (by omega)⟩
  have hsl : ∀ b ∈ σ0.live, b ∈ σ.live := fun b hb => by
    obtain ⟨-, -, bs0, -, hl0, -⟩ := hB
    exact hl0.symm.subset (List.mem_append_right _ hb)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hB1 := built_leaf hpre hS hA hc h4 hB hblk hm hw0 hl wk
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp1]
    show ((iv i).envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (src_std hpre hS hA hc h4).frame']
    exact BitVec.add_zero _
  have hbuf1 := buf_keep hbuf (hm.sameOutside_within hA.wf hw0) (hbufR fun q hq hin =>
    not_built hB (lim_not_built hpre hS hA hc hl hq).1 (lim_not_built hpre hS hA hc hl hq).2 hin)
  refine Eventually.mono (child_call (B := ir2 i) hIH hSr hh hpre hA hc h4 rfl rfl rfl hB.1 hsl hdf
    hblk5 (j := i + 1) (by omega) hm hpc hw0 hl wk lo (o := 64) (rj := 33) (by decide) (by decide)
    (σc := σv i) ok cov (fun d => align_ok hpre hS hcr (d := d) (base0 hA hc).1) rsp1 rdi1 rsi1 rdx1
    h28 ?_) fun st2 h => h.symm
  intro st2 σ' c bs hrtc hk2 hs2 hown2 hnode hent hperm hnew hl' hw33 hw34 hw35 hdf2
  have hR : ∀ q, (σ.own q ∨ scratch st1.data (S - 192) q ∨ ((m0.dmem.get? q).isSome ∧ ¬σ0.own q) ∨
      (st1.data.dmem.get? q).isNone) → ¬InRegions (xs ++ t.blocks) q := fun q hq hin => by
    obtain ⟨-, hno, hsome⟩ := built_byte hB1 hin
    rcases hq with h' | h' | h' | h'
    · exact hno h'
    · exact built_not_scratch hC (Sr := S - 192) (by omega) hB1 hrsp hin h'
    · exact not_built hB1 h'.1 h'.2 hin
    · rw [Option.isNone_iff_eq_none.mp h'] at hsome; cases hsome
  have hB2 := built_call hB1 hrtc hk2 hown2 hs2 hR hl' hnew
  refine ⟨hdf2, key, c, (edgesOf n)[i + 1], hkey, h23, h0, h8, hL,
    buf_keep hbuf1 hs2 (hbufR hR), fun j => ?_, List.getElem?_eq_getElem (by omega), hent, hw33, ?_, hw35,
    hnode, σ', t, innerK_congr (fun j hj => by rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl) hCt, ht,
    hB2.perm ((List.perm_append_comm).trans (List.Perm.append_left _ hperm))⟩
  · obtain ⟨j, hj⟩ := j
    match j, hj with
    | 0, _ => exact hv ⟨0, by decide⟩
    | 1, _ => exact hv ⟨1, by decide⟩
    | 2, _ => exact hv ⟨2, by decide⟩
  · rw [hw34]

/-- `Pch` over memory a step left alone. -/
theorem pch_same {i : Nat} {d d' : MachineData} (hP : Pch rt σ0 m0 h n i g d)
    (hsame : ∀ a, d'.dmem.get? a = d.dmem.get? a) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) :
    Pch rt σ0 m0 h n i g d' := by
  obtain ⟨-, key, c, e, hkey, h23, h0, h8, hL, hbuf, hv, he, hent, h33, h34, h35, hnode, σ, t, hCt, ht,
    hB⟩ := hP
  exact ⟨hdf, key, c, e, hkey, h23, h0, h8, hL,
    buf_keep (R := fun _ => False) hbuf (fun a _ => hsame a) fun _ h => h.elim, hv, he, hent, h33, h34,
    h35, nodeAt_congr _ hnode fun a _ => hsame a, σ, t, hCt, ht,
    hB.frame (hB.1.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
      (fun _ _ _ _ h => h)) hk (R := fun _ => False) (fun a _ => hsame a) fun _ h => h.elim⟩

/-- **Child `i + 1`'s clone's root**: not null (a live block), so `iy i`, the root a region. -/
theorem ir2_gen (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {i : Nat}
    {S0 S1 : SState}
    (hw : run code jt cuts (ir2 i).i (ir2 i).S = some
      [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0), true)], S0, .call "malloc" 96⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0), false)], S1, .at 88⟩])
    (hc : Std0 (ir2 i) = true) (hcy : Std0 (iy i) = true) (hborn : 6 ∈ (iy i).born)
    (ok1 : edgeOk2 [] (ir2 i) (iy i) 6 S1 [] = true) (hw1 : writesWithin S1 [] = true)
    (cov1 : ((ir2 i).dirty ++ []).all (covered [] [] (ir2 i) (iy i)) = true)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ir2 i) (Pch rt σ0 m0 h n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy i) (Pch rt σ0 m0 h n i) g' st' (rtRel σ0.own)) st := by
  have hP := hA.p
  obtain ⟨hdf, key, c, e, hkey, -, -, -, -, -, -, -, -, h33, -, -, -, σ, t, hCt, ht, hB⟩ := hA.p
  have hh := hCt.1
  have hsrcN := (pre_parts hpre).2.2.2.2.2.1
  have hes := (nodeAt_child hsrcN hh).1
  have hsz := innerK_size hCt (by omega)
  have h4 : (ir2 i).rs[4]? = some (4, Node.size (edgesOf n)) := by rw [size_inner hsrcN hh]; rfl
  have hcm : (c.addr, Node.size (edgesOf c)) ∈ (((⟨key.2.1.length, g 32⟩ : Buf).block 8 ++ c.blocks) ++
      t.blocks) := List.mem_append_left _ (List.mem_append_right _ (node_block c))
  have htm : (t.addr, Node.size (edgesOf t)) ∈ (((⟨key.2.1.length, g 32⟩ : Buf).block 8 ++ c.blocks) ++
      t.blocks) := List.mem_append_right _ (node_block t)
  obtain ⟨hlive, hnb⟩ := built_live hB hcm
  have hc0 : c.addr ≠ 0 := (hB.1.1.2.1.2.2 _ hlive).2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact absurd ((zero_test (.var 33) hcd.1).mp rfl) (show g 33 ≠ 0 by rw [h33]; exact hc0)
  · have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf hw1) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hap : Apart c.addr (Node.size (edgesOf c)) t.addr (Node.size (edgesOf t)) := by
      have hok := (built_ok hB).1
      exact (List.pairwise_append.mp hok).2.2 _ (List.mem_append_right _ (node_block c)) _ (node_block t)
    refine .done _ ⟨_, hA.next (B := iy i) hm hpc ok1 ?_ (fun q hq => by cases hq)
      (align_ok hpre hS hcy (base0 hA hc).1)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov1 h)) .inr)
      (pch_same hP hsame hk ((df_leaf hm).trans hdf))⟩
    refine fresh_block (sz' := Node.size (edgesOf c)) (p := 6) rfl hborn (b := g 33) (sz := 544) rfl
      (by rw [h33]; exact hnb.kept hk) (size_le _).1 (by decide)
      (low_ok hpre hS hA hc h4 hcy (by rw [size_inner hsrcN hh]; rfl) fun _ _ => rfl)
      fun r2 h1 h2 b2 n2 hb2 => ?_
    obtain rfl : r2 = 5 := by omega
    have : ((iy i).regions (gOf [] ((ir2 i).envAt k g st.data)))[5]? = some (g 29, 640) := rfl
    rw [this, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h33, ← ht, ← hsz]
    have := (size_le (edgesOf c)).1
    unfold Apart at hap ⊢
    omega

/-- **Key `i` and child `i + 1`'s clone appended** by a leaf of `iy i`: the node over the source's
first `i + 1` keys and `i + 2` children, its count the count so far, the clone's and one. -/
theorem push_inner (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {i : Nat}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy i) (Pch rt σ0 m0 h n i) g st (rtRel σ0.own))
    (hc : Std0 (iy i) = true) {Sy : SState} {st' : MachineState}
    (hm : Match ((iy i).envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimInner i lim = true) (wk : WriteOk 5 [1] (iy i) lim = true)
    (hpush : PushOk i (.var 23) (.var 32) (.var 23) ivVal Sy = true) (hlk : LinkOk i Sy = true) :
    ∃ σ ks cs, Built rt σ0 m0 σ st'.data h (.mk (g 29) ks cs) [] ∧
      ks.map (·.2) = ((keysOf n).take (i + 1)).map (·.2) ∧ ks.length = i + 1 ∧
      cs.map Node.entries = ((edgesOf n).take (i + 2)).map Node.entries ∧
      count (.mk (g 29) ks cs) = (g 30).toNat + (g 35).toNat + 1 := by
  have hC := ctx hpre hS
  obtain ⟨hdf, key, c, e, hkey, h23, h0, h8, hL, hbuf, hv, he, hent, h33, -, h35, hnode, σ, t, hCt, ht,
    hB⟩ := hA.p
  have hh := hCt.1
  have hsrcN := (pre_parts hpre).2.2.2.2.2.1
  have hes := (nodeAt_child hsrcN hh).1
  have hsz := innerK_size hCt (by omega)
  obtain ⟨-, -, -, -, ks, cs, rfl, hks, hcs, h30⟩ := hCt
  have hik : i < (keysOf n).length := (List.getElem?_eq_some_iff.mp hkey).1
  have hkk : (keysOf n)[i] = key := (List.getElem?_eq_some_iff.mp hkey).2
  have hee : (edgesOf n)[i + 1] = e := (List.getElem?_eq_some_iff.mp he).2
  have hlk' : ks.length = i := by
    have := congrArg List.length hks
    simp only [List.length_map, List.length_take] at this
    omega
  have h4 : (iy i).rs[4]? = some (4, Node.size (edgesOf n)) := by rw [size_inner hsrcN hh]; rfl
  have hstdc := src_std hpre hS hA hc h4
  obtain ⟨-, -, -, hl11, -, -⟩ := src_loads hpre hS hA hc h4 hik
  have hb5 : ((iy i).envAt k g st.data).regions[5]? = some (g 29, 640) := rfl
  have hb6 : ((iy i).envAt k g st.data).regions[6]? = some (g 33, 544) := rfl
  set xs := (⟨key.2.1.length, g 32⟩ : Buf).block 8 with hxs
  have hok := built_ok hB
  have htm' : (g 29, 640) ∈ (Node.mk (g 29) ks cs).blocks := by
    have := node_block (Node.mk (g 29) ks cs)
    rwa [hsz] at this
  have hcm : (c.addr, Node.size (edgesOf c)) ∈ (xs ++ c.blocks) ++ (Node.mk (g 29) ks cs).blocks :=
    List.mem_append_left _ (List.mem_append_right _ (node_block c))
  obtain ⟨hlive5, hnb5⟩ := built_live hB (List.mem_append_right _ htm')
  obtain ⟨hlive6, hnb6⟩ := built_live hB hcm
  have hnw5 : NoWrap (g 29) 640 := hnb5.2.1
  have hnwc : NoWrap c.addr (Node.size (edgesOf c)) := hnb6.2.1
  have hcsz := size_le (edgesOf c)
  -- the spare blocks (the key's buffer, the clone's) and the node's are apart
  have hapT : ∀ b ∈ xs ++ c.blocks, ∀ b' ∈ (Node.mk (g 29) ks cs).blocks, Apart b.1 b.2 b'.1 b'.2 :=
    fun b hb b' hb' => (List.pairwise_append.mp hok.1).2.2 b hb b' hb'
  have hnwAll : ∀ b ∈ (xs ++ c.blocks) ++ (Node.mk (g 29) ks cs).blocks, NoWrap b.1 b.2 := hok.2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtOk rt σ0 m0 σ st'.data := rtOk_leaf hC hA hstdc hm hw wk hB.1 fun r hr b sz hb => by
    have : r < 7 := by have := regions_lt (B := (iy i).toCut) (g' := g) hb; have : (iy i).rs.length = 7 := rfl; omega
    rcases (by omega : r = 5 ∨ r = 6) with rfl | rfl
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Term.blk_ok hB.1 (by norm_num) hlive5 hnb5
    · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨-, hga, hno⟩ := Term.blk_ok hB.1 (by omega) hlive6 hnb6
      rw [h33]
      unfold NoWrap at hnwc
      exact ⟨by decide, fun l hl t ht hin => hga l hl t ht (inRange_sub (o := 0) (by simpa using hin)
        (by omega) (by omega)), fun i hi => hno i (by omega)⟩
  -- the leaf's writes: the entry's memory, the append's ranges, the clone's parent link
  have hcases : ∀ q, InLim ((iy i).envAt k g st.data) lim q →
      ((m0.dmem.get? q).isSome ∧ ¬σ0.own q) ∨ InW (g 29) (appendW i [c]) q ∨
        InW c.addr [(0, 8), (536, 2)] q := fun q ⟨w, hw', b, sz, hb, h1, h2⟩ => by
    have hq := List.all_eq_true.mp hl w hw'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_eq_mem] at hq
    rcases hq with ((((⟨h0', hs⟩ | ⟨h1', hs⟩) | ⟨⟨⟨h5, hle⟩, h640⟩, hwm⟩) | h6a) | h6b)
    · exact .inl (lim_not_built hpre hS hA hc (lim := [w]) (by simp [LimFR, h0', hs])
        ⟨w, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · exact .inl (lim_not_built hpre hS hA hc (lim := [w]) (by simp [LimFR, h1', hs])
        ⟨w, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · rw [h5, hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnw5
      refine .inr (.inl ⟨(w.2.1, w.2.2 - w.2.1), by
        simp only [appendW, List.map_cons, List.map_nil, List.cons_append, List.nil_append]; exact hwm,
        (inRange_iff ?_).mpr ⟨?_, ?_⟩⟩) <;>
        simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    · subst h6a
      rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnwc
      rw [h33] at h1 h2
      dsimp only at h1 h2
      refine .inr (.inr ⟨(0, 8), by simp, (inRange_iff ?_).mpr ⟨?_, ?_⟩⟩) <;>
        simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    · subst h6b
      rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnwc
      rw [h33] at h1 h2
      dsimp only at h1 h2
      refine .inr (.inr ⟨(536, 2), by simp, (inRange_iff ?_).mpr ⟨?_, ?_⟩⟩) <;>
        simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hso := hm.sameOutside_within hA.wf hw
  -- a byte of the node's block, of the append's ranges, of the clone's link
  have hinT : ∀ q, InW (g 29) (appendW i [c]) q → InRegions (Node.mk (g 29) ks cs).blocks q := by
    rintro q ⟨w, hw', hr⟩
    refine ⟨(g 29, 640), htm', inRange_sub hr ?_ (by unfold NoWrap at hnw5; omega)⟩
    simp only [appendW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw'
    show w.1 + w.2 ≤ 640
    rcases hw' with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hinC : ∀ q, InW c.addr [(0, 8), (536, 2)] q → InRange c.addr (Node.size (edgesOf c)) q := by
    rintro q ⟨w, hw', hr⟩
    refine inRange_sub hr ?_ (by unfold NoWrap at hnwc; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl <;> dsimp only <;> omega
  have hcT : ∀ q, InRange c.addr (Node.size (edgesOf c)) q → ¬InRegions (Node.mk (g 29) ks cs).blocks q :=
    fun q hr ⟨b', hb', hr'⟩ => not_apart_of hr hr' hnwc (hnwAll b' (List.mem_append_right _ hb'))
      (hapT _ (List.mem_append_right _ (node_block c)) b' hb')
  have hTc : ∀ q, InRegions (Node.mk (g 29) ks cs).blocks q → ¬InRegions c.blocks q :=
    fun q ⟨b', hb', hr'⟩ ⟨b, hb, hr⟩ => not_apart_of hr hr' (hnwAll b (List.mem_append_left _
      (List.mem_append_right _ hb))) (hnwAll b' (List.mem_append_right _ hb'))
      (hapT b (List.mem_append_right _ hb) b' hb')
  -- the key's buffer: in the spare blocks
  have hbuf' := buf_keep hbuf hso fun q hq hin => by
    obtain ⟨b, hb, hr⟩ := inRegions_block hin
    have hbx : b ∈ (xs ++ c.blocks) ++ (Node.mk (g 29) ks cs).blocks :=
      List.mem_append_left _ (List.mem_append_left _ hb)
    rcases hcases q hq with ⟨hm0, ho⟩ | hw' | hw'
    · exact not_built hB hm0 ho ⟨b, hbx, hr⟩
    · obtain ⟨b', hb', hr'⟩ := hinT q hw'
      exact not_apart_of hr hr' (hnwAll b hbx) (hnwAll b' (List.mem_append_right _ hb'))
        (hapT b (List.mem_append_left _ hb) b' hb')
    · have hr' := hinC q hw'
      have hcx := List.mem_append_left (Node.mk (g 29) ks cs).blocks
        (List.mem_append_right xs (node_block c))
      refine not_apart_of hr hr' (hnwAll b hbx) (hnwAll _ hcx) ?_
      have := (List.pairwise_append.mp (List.pairwise_append.mp hok.1).1).2.2 b hb _ (node_block c)
      exact this
  -- the append's words
  obtain ⟨hlen', hkey', hv'⟩ := push_words (key := key) hm hb5 (by norm_num) hnw5 (by omega) hpush h23 h23
    rfl h0 h8 hL hbuf' fun j => hv j
  obtain ⟨we, wp, wj⟩ := linkOk_at hlk
  have hedge := usize_wrote (o := 552 + 8 * i) hm hb5 (by omega) we
  have hpar := usize_wrote (o := 0) hm hb6 (by decide) wp
  have hidx := word16_wrote (o := 536) hm hb6 (by decide) (by omega) wj
  have hp6 : (Sym.ptr 6 0).eval ((iy i).envAt k g st.data) = c.addr := by
    show ((iy i).envAt k g st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb6]; exact (BitVec.add_zero _).trans h33
  have hp5 : (Sym.ptr 5 0).eval ((iy i).envAt k g st.data) = g 29 := by
    show ((iy i).envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb5]; exact BitVec.add_zero _
  rw [hp6] at hedge
  rw [hp5, h33, show off c.addr 0 = c.addr from BitVec.add_zero _] at hpar
  rw [h33] at hidx
  have hcn : NodeAt st'.data.dmem (h - 1) (some (g 29, i + 1)) c :=
    nodeAt_relink hnode ⟨(List.pairwise_append.mp (List.pairwise_append.mp hok.1).1).2.1,
      fun b hb => hnwAll b (List.mem_append_left _ (List.mem_append_right _ hb))⟩ hpar hidx
      (hso.mono fun q hq => by
        rcases hcases q hq with ⟨hm0, ho⟩ | hw' | hw'
        · exact .inl fun hin => not_built hB hm0 ho ⟨_, List.mem_append_left _ (List.mem_append_right _
            hin.choose_spec.1), hin.choose_spec.2⟩
        · exact .inl (hTc q (hinT q hw'))
        · exact .inr hw')
  have hB' := built_push (cs := [c]) (key := (⟨key.2.1.length, g 32⟩, key.2.1, key.2.2)) hB (by omega)
    ⟨fun h0 => absurd h0 (by omega), fun _ => rfl⟩ hrt' hk
    (R := fun q => ((m0.dmem.get? q).isSome ∧ ¬σ0.own q) ∨ InW c.addr [(0, 8), (536, 2)] q)
    (hso.mono fun q hq => by
      rcases hcases q hq with h' | h' | h'
      · exact .inl (.inl h')
      · rw [hlk']; exact .inr h'
      · exact .inl (.inr h'))
    (fun q hq hin => hq.elim (fun h' => not_built hB h'.1 h'.2 (inRegions_right hin))
      fun h' => hcT q (hinC q h') hin)
    (by rw [hlk']; exact hlen') (by rw [hlk']; exact hkey') (by rw [hlk']; exact hv')
    (fun c' hc' => by
      simp only [List.mem_singleton] at hc'
      subst hc'
      rw [hlk']
      exact ⟨hedge, hcn⟩)
    (by simp [hxs])
  refine ⟨σ, _, _, hB', ?_, by simp [hlk'], ?_, ?_⟩
  · rw [List.map_append, hks, map_take_succ hik, hkk]
    rfl
  · rw [List.map_append, hcs, show i + 2 = i + 1 + 1 from rfl,
      map_take_succ (l := edgesOf n) (i := i + 1) (by omega), hee]
    simp [hent]
  · have hcc : count c = count e := by unfold count; rw [hent]
    rw [h30, h35, ← hcc, count_mk, count_mk]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_append, List.length_singleton]
    omega

/-- **Key `i` and child `i + 1` appended**: a height mismatch panics; else key `i + 1`, or the
return. -/
theorem iy_gen (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {i : Nat}
    {S0 S1 S2 : SState}
    (hw : run code jt cuts (iy i).i (iy i).S = some
      [⟨[(cN i, true), (.cmp .eq .W64 (.var 34) (.var 26), true)], S0, .at 52⟩,
        ⟨[(cN i, false), (.cmp .eq .W64 (.var 34) (.var 26), true)], S1, .ret (.var 16)⟩,
        ⟨[(.cmp .eq .W64 (.var 34) (.var 26), false)], S2,
          .call "_RNvNtCskADBYZwJmSU_4core9panicking5panic" 243⟩])
    (hc : Std0 (iy i) = true) {lim0 lim1 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 σy (iy i) (il (i + 1)) 6 S0 lim0 = true)
    (cov0 : (((iy i).dirty ++ lim0).filter (·.1 != 6)).all (covered σy [] (iy i) (il (i + 1))) = true)
    (sm0 : ((iy i).dirty ++ lim0).all (fun q => q.1 != 6 || decide (q.2.2 ≤ 544)) = true)
    (hw0 : writesWithin S0 lim0 = true) (hl0 : LimInner i lim0 = true)
    (wk0 : WriteOk 5 [1] (iy i) lim0 = true)
    (pu0 : PushOk i (.var 23) (.var 32) (.var 23) ivVal S0 = true) (lk0 : LinkOk i S0 = true)
    (ex1 : exitOk 192 (iy i).toCut S1 (.var 16) lim1 = true) (x1 : ExOk (iy i) lim1 = true)
    (hw1 : writesWithin S1 lim1 = true) (hl1 : LimInner i lim1 = true)
    (wk1 : WriteOk 5 [1] (iy i) lim1 = true)
    (pu1 : PushOk i (.var 23) (.var 32) (.var 23) ivVal S1 = true) (lk1 : LinkOk i S1 = true)
    (re1 : ResW (.var 31) (.bin .add .W64 (.bin .add .W64 (.var 35) (.var 30)) (.lit 1)) S1 = true)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (iy i) (Pch rt σ0 m0 h n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il (i + 1)) (Pil rt σ0 m0 h n (i + 1)) g' st'
          (rtRel σ0.own)) st := by
  obtain ⟨hdf, key, c, e, hkey, -, -, -, -, -, -, -, -, h33, -, -, -, σ, t, hCt, ht, hB⟩ := hA.p
  obtain ⟨hh, h26, h28, h31, -⟩ := hCt
  have hsrcN := (pre_parts hpre).2.2.2.2.2.1
  have hcnt := (pre_parts hpre).2.2.2.2.2.2.1
  have hes := (nodeAt_child hsrcN hh).1
  have hik : i < (keysOf n).length := (List.getElem?_eq_some_iff.mp hkey).1
  have h4 : (iy i).rs[4]? = some (4, Node.size (edgesOf n)) := by rw [size_inner hsrcN hh]; rfl
  obtain ⟨-, -, l538, hl11, -, -⟩ := src_loads hpre hS hA hc h4 hik
  have cn : (cN i).eval ((iy i).envAt k g st.data) = decide (i + 1 < (keysOf n).length) :=
    cond_next (by omega) (by omega) l538
  -- the count of a copy over the source's first keys and children
  have hle : ∀ (ks : List (Buf × List Nat × E)) (cs : List Node),
      ks.map (·.2) = ((keysOf n).take (i + 1)).map (·.2) → ks.length = i + 1 →
      cs.map Node.entries = ((edgesOf n).take (i + 2)).map Node.entries →
      count (.mk (g 29) ks cs) < 2 ^ 64 := fun ks cs _ hl hc' => by
    have := count_take (a := n.addr) (keys := keysOf n) (a' := g 29) (ks := ks) (by omega) hc'
    rw [← node_eta] at this
    omega
  have hcsz : ∀ (ks : List (Buf × List Nat × E)) (cs : List Node),
      count (.mk (g 29) ks cs) = (g 30).toNat + (g 35).toNat + 1 → count (.mk (g 29) ks cs) < 2 ^ 64 →
      (Sym.eval ((iy i).envAt k g st.data) (.bin .add .W64 (.bin .add .W64 (.var 35) (.var 30)) (.lit 1))).toNat =
        count (.mk (g 29) ks cs) := fun ks cs h1 h2 => by
    show (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 35) (g 30)) (BitVec.ofNat 64 1)).toNat = _
    rw [add3_toNat (by omega)]
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- key `i + 1`
    have hiN : i + 1 < (keysOf n).length := by
      have : (cN i).eval ((iy i).envAt k g st.data) = true := hcd.1; rw [cn] at this; simpa using this
    obtain ⟨σ', ks, cs, hB', hks, hlk, hcs, hcount⟩ := push_inner hpre hS hA hc hm hw0 hl0 wk0 pu0 lk0
    have hlt := hle ks cs hks hlk hcs
    obtain ⟨-, hnb5⟩ := built_live hB (List.mem_append_left _ (List.mem_append_right _ (node_block c)))
    have hsz := size_le (edgesOf c)
    refine .done _ (.inr (.inr ⟨_, hA.next (B := il (i + 1)) hm hpc ok0 (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq) (fun a ha => ?_)
      ⟨(df_leaf hm).trans hdf, hiN, σ', .mk (g 29) ks cs, ⟨hh, h26, h28, h31, ks, cs, rfl, hks, hcs,
        hcsz ks cs hcount hlt⟩, rfl, hB'⟩⟩))
    rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · by_cases h6 : q.1 = 6
      · have hb6 : ((iy i).envAt k g st.data).regions[6]? = some (g 33, 544) := rfl
        rw [h6, hb6, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have hq' : q.2.2 ≤ 544 := by
          have := List.all_eq_true.mp sm0 q hq
          simpa [h6] using this
        have hnw : NoWrap c.addr (Node.size (edgesOf c)) := hnb5.2.1
        unfold NoWrap at hnw
        rw [h33] at h1 h2
        exact .inr (new_byte hnb5 ((inRange_iff (a := a) hnw).mpr ⟨by omega, by omega⟩))
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) cov0
          ⟨q, List.mem_filter.mpr ⟨hq, by simpa using h6⟩, b, sz, hb, h1, h2⟩)
    · exact .inr ha
  · -- the last key: the return
    have hiN : i + 1 = (keysOf n).length := by
      have : (cN i).eval ((iy i).envAt k g st.data) = false := hcd.1; rw [cn] at this; simp at this; omega
    obtain ⟨σ', ks, cs, hB', hks, hlk, hcs, hcount⟩ := push_inner hpre hS hA hc hm hw1 hl1 wk1 pu1 lk1
    have hlt := hle ks cs hks hlk hcs
    rw [hiN, List.take_length] at hks
    rw [show i + 2 = (edgesOf n).length by omega, List.take_length] at hcs
    have hent : (Node.mk (g 29) ks cs).entries = n.entries := by
      conv_rhs => rw [node_eta n]
      exact entries_copy hks hcs
    have hcn : count n = count (.mk (g 29) ks cs) := by unfold count; rw [hent]
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc ex1
    obtain ⟨w0, w8, w16⟩ := resW_at re1
    have hb1 : ((iy i).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      rw [region_get hc (by decide), ← (base0 hA hc).2.1]; rfl
    have hb5 : ((iy i).envAt k g st.data).regions[5]? = some (g 29, 640) := rfl
    have hp5 : (Sym.ptr 5 0).eval ((iy i).envAt k g st.data) = g 29 := by
      show ((iy i).envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb5]; exact BitVec.add_zero _
    have r0 := usize_wrote (o := 0) hm hb1 (by decide) w0
    have r8 := usize_wrote (o := 8) hm hb1 (by decide) w8
    have r16 := usize_wrote (o := 16) hm hb1 (by decide) w16
    rw [hp5, show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at r0
    change UsizeAt _ _ (g 31).toNat at r8
    rw [h31] at r8
    rw [hcsz ks cs hcount hlt, ← hcn] at r16
    exact .done _ (.inr (.inl (exit_post hpre hS hA hc x1 e1 e2 e3 e4 hB' r0 r8 r16 hent
      ((df_leaf hm).trans hdf))))
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
