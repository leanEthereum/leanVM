module

public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafKit

/-!
# `clone_subtree`: the leaf loop, for any key index

The loop's cuts at key `i`, each from its walk's leaves: `ll i` (an empty key appended, or the
key's `malloc`), `lk i` (a null buffer stops), `lq i` (the key's `memcpy`), `lc i` (the key
appended). The walks are `Leaf.lean`'s, one per `i`.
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

/-! ## After a key's `malloc` -/

/-- Key `i` of the source: its buffer (22), its length (23) and its bytes (24) the ghosts'; the copy
so far a leaf holding the first `i` keys, and the spare blocks `xs`. -/
def KeyAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Node) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) (key : Buf × List Nat × E) (xs : List (BitVec 64 × Nat)) :
    Prop :=
  (keysOf n)[i]? = some key ∧ g 22 = key.1.ptr ∧ (g 23).toNat = key.2.1.length ∧
    (g 24).toNat = 8 * key.2.1.length ∧ 0 < key.2.1.length ∧ ∃ σ ks,
      ks.map (·.2) = ((keysOf n).take i).map (·.2) ∧ Built rt σ0 m0 σ d 0 (.mk (g 20) ks []) xs

/-- At `lk i`: `malloc`'s result (21) null with no spare block, or the key's new buffer. -/
def Pk [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ ∃ key, (g 21 = 0 ∧ KeyAt rt σ0 m0 n i g d key []) ∨
    (g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ KeyAt rt σ0 m0 n i g d key [(g 21, 8 * key.2.1.length)])

/-- At `lq i`: the key's new buffer. -/
def Pq [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ ∃ key, g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
    KeyAt rt σ0 m0 n i g d key [(g 21, 8 * key.2.1.length)]

/-- At `lc i`: the key's new buffer holds the key. -/
def Pc [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ ∃ key, g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
    KeyAt rt σ0 m0 n i g d key [(g 21, 8 * key.2.1.length)] ∧
    ∀ j (hj : j < key.2.1.length), UsizeAt d.dmem (off (g 21) (8 * j)) key.2.1[j]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The source's words at a leaf cut: key `i`'s buffer, length and the source's length. -/
theorem src_loads (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    (h4 : c.rs[4]? = some (4, 544)) {i : Nat} (hi : i < (keysOf n).length) :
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
theorem key_size {h : Nat} (hpre : ClonePre rt S σ0 h par n m0) {i : Nat} (hi : i < (keysOf n).length)
    (hL : (keysOf n)[i].2.1.length ≠ 0) : 8 * (keysOf n)[i].1.cap < 2 ^ 64 := by
  obtain ⟨⟨⟨-, -, -, hle, -, hp0, -⟩, -⟩, -⟩ := src_key (pre_parts hpre).2.2.2.2.2.1 hi
  have hkb := key_mem hi (by omega)
  have hnw := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_of_mem _ hkb)).1.1
  unfold NoWrap at hnw
  have : (keysOf n)[i].1.ptr.toNat ≠ 0 := fun h0 => hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  dsimp only at hnw
  omega

/-- A leaf cut with the source (region 4, a leaf) is standard. -/
theorem leaf_std (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    (h4 : c.rs[4]? = some (4, 544)) : StdCut 192 5 [1] [] σ0 S m0 c g :=
  std_cut hpre hS hA hc fun x sz hx => by
    rw [h4] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    refine ⟨rfl, ?_, by decide⟩
    obtain ⟨a, keys, es⟩ := n
    have hes := size_leaf' (pre_parts hpre).2.2.2.2.2.1
    subst hes
    rw [blocks_mk]; exact List.mem_cons_self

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

/-- The ghosts after a key's `malloc`: the key's buffer, length and bytes. -/
def σk (i : Nat) : List (Nat × Sym) :=
  [(22, .load 4 (16 + 24 * i) 8), (23, .load 4 (24 + 24 * i) 8),
    (24, .bin .mul .W64 (.load 4 (24 + 24 * i) 8) (.lit 8))]

/-- **Key `i` appended by a leaf** whose key words are `cap`, `ptr`, `len`, and the next cut `ll (i + 1)`
or the return. -/
theorem push_next (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    (h4 : c.rs[4]? = some (4, 544)) (h5r : c.rs[5]? = some (20, 544)) (h6 : c.rs.length = 6)
    {i : Nat} (hi : i < (keysOf n).length) {σ : RtState} {ks : List (Buf × List Nat × E)}
    {xs : List (BitVec 64 × Nat)} (hB : Built rt σ0 m0 σ st.data 0 (.mk (g 20) ks []) xs)
    (hks : ks.map (·.2) = ((keysOf n).take i).map (·.2))
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimPush i lim = true)
    {cap ptr len : Sym} (hpush : PushOk i cap ptr len Sy = true) {p : BitVec 64}
    (hcap : (cap.eval (c.envAt k g st.data)).toNat = (keysOf n)[i].2.1.length)
    (hlen : (len.eval (c.envAt k g st.data)).toNat = (keysOf n)[i].2.1.length)
    (hptr : ptr.eval (c.envAt k g st.data) = p) (hp0 : p ≠ 0) (hp8 : p.toNat % 8 = 0)
    (hbuf : ∀ j (hj : j < (keysOf n)[i].2.1.length), UsizeAt st'.data.dmem (off p (8 * j)) (keysOf n)[i].2.1[j])
    (hxs : xs.Perm ((⟨(keysOf n)[i].2.1.length, p⟩ : Buf).block 8)) :
    ∃ ks', ks'.map (·.2) = ((keysOf n).take (i + 1)).map (·.2) ∧ ks'.length = i + 1 ∧
      Built rt σ0 m0 σ st'.data 0 (.mk (g 20) ks' []) [] := by
  have hlk : ks.length = i := by
    have := congrArg List.length hks
    simp only [List.length_map, List.length_take] at this
    omega
  have hkey : (keysOf n)[ks.length]? = some (keysOf n)[i] := by
    rw [hlk]; exact List.getElem?_eq_getElem hi
  obtain ⟨-, -, -, hl11, hle, h63⟩ := src_loads hpre hS hA hc h4 hi
  have hB' := push_leaf hpre hS hA hc h4 h5r h6 hB (by omega) hm hw (by rw [hlk]; exact hl)
    (by rw [hlk]; exact hpush) hkey hcap hlen hptr hp0 hp8 (by omega) hbuf hxs
  refine ⟨_, ?_, by simp [hlk], hB'⟩
  rw [List.map_append, hks, map_take_succ hi]
  rfl

/-- **The loop at key `i`**: an empty key appended (then key `i + 1`, or the return), or the key's
`malloc`. -/
theorem ll_gen (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0) {i : Nat} {S0 S1 S2 : SState}
    (hw : run code jt cuts (ll i).i (ll i).S = some [⟨[(cN i, true), (cZ i, true)], S0, .at 163⟩,
      ⟨[(cN i, false), (cZ i, true)], S1, .ret (.var 16)⟩, ⟨[(cZ i, false)], S2, .call "malloc" 172⟩])
    (hc : Std0 (ll i) = true) {lim0 lim1 lim2 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 [] (ll i) (ll (i + 1)) 6 S0 lim0 = true)
    (cov0 : ((ll i).dirty ++ lim0).all (covered [] [] (ll i) (ll (i + 1))) = true)
    (hw0 : writesWithin S0 lim0 = true) (hl0 : LimPush i lim0 = true)
    (pu0 : PushOk i (.load 4 (24 + 24 * i) 8) (.lit 8) (.load 4 (24 + 24 * i) 8) S0 = true)
    (ex1 : exitOk 192 (ll i).toCut S1 (.var 16) lim1 = true) (x1 : ExOk (ll i) lim1 = true)
    (hw1 : writesWithin S1 lim1 = true) (hl1 : LimPush i lim1 = true)
    (pu1 : PushOk i (.load 4 (24 + 24 * i) 8) (.lit 8) (.load 4 (24 + 24 * i) 8) S1 = true)
    (re1 : ResOk (i + 1) S1 = true)
    (ok2 : callOk2 (σk i) [(.rax, 21)] [] (ll i) (lk i) 6 S2 lim2 [] [] = true)
    (cov2 : ((ll i).dirty ++ lim2 ++ []).all (covered (σk i) (exOf [(.rax, 21)] []) (ll i) (lk i)) = true)
    (hw2 : writesWithin S2 lim2 = true) (hl2 : LimFR lim2 = true) (wk2 : WriteOk 5 [1] (ll i) lim2 = true)
    (rsp2 : S2.reg .rsp = some (.ptr 0 0))
    (rdi2 : S2.reg .rdi = some (.bin .mul .W64 (.load 4 (24 + 24 * i) 8) (.lit 8)))
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll i) (Pl rt σ0 m0 0 n i) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (i + 1)) (Pl rt σ0 m0 0 n (i + 1)) g' st') ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk i) (Pk rt σ0 m0 0 n i) g' st') st := by
  have hS : 192 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨hdf, -, hi, σ, ks, hB, hks⟩ := hA.p
  have h4 : (ll i).rs[4]? = some (4, 544) := rfl
  have h5r : (ll i).rs[5]? = some (20, 544) := rfl
  have h6 : (ll i).rs.length = 6 := rfl
  obtain ⟨l16, l24, l538, hl11, hle, h63⟩ := src_loads hpre hS hA hc h4 hi
  have hL64 : (keysOf n)[i].2.1.length < 2 ^ 64 := by omega
  have cz : (cZ i).eval ((ll i).envAt k g st.data) = decide ((keysOf n)[i].2.1.length = 0) :=
    cond_zero_load hL64 l24
  have cn : (cN i).eval ((ll i).envAt k g st.data) = decide (i + 1 < (keysOf n).length) :=
    cond_next (by omega) (by omega) l538
  have e24 : ((Sym.load 4 (24 + 24 * i) 8).eval ((ll i).envAt k g st.data)).toNat =
      (keysOf n)[i].2.1.length := by
    show (((ll i).envAt k g st.data).load 4 (24 + 24 * i) 8).toNat = _
    rw [l24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- an empty key, then key `i + 1`
    have hL0 : (keysOf n)[i].2.1.length = 0 := by
      have : (cZ i).eval ((ll i).envAt k g st.data) = true := hcd.2.1; rw [cz] at this; simpa using this
    have hiN : i + 1 < (keysOf n).length := by
      have : (cN i).eval ((ll i).envAt k g st.data) = true := hcd.1; rw [cn] at this; simpa using this
    obtain ⟨ks', hks', -, hB'⟩ := push_next hpre hS hA hc h4 h5r h6 hi hB hks hm hw0 hl0 pu0
      (p := 8) e24 e24 rfl (by decide) (by decide) (fun j hj => by omega) (by simp [Buf.block, hL0])
    exact .done _ (.inr (.inl ⟨_, hA.next (B := ll (i + 1)) hm hpc ok0 (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov0 h)) .inr)
      ⟨(df_leaf hm).trans hdf, rfl, hiN, σ, ks', hB', hks'⟩⟩))
  · -- an empty key, the last: the return
    have hL0 : (keysOf n)[i].2.1.length = 0 := by
      have : (cZ i).eval ((ll i).envAt k g st.data) = true := hcd.2.1; rw [cz] at this; simpa using this
    have hiN : i + 1 = (keysOf n).length := by
      have : (cN i).eval ((ll i).envAt k g st.data) = false := hcd.1; rw [cn] at this; simp at this; omega
    obtain ⟨ks', hks', hlen', hB'⟩ := push_next hpre hS hA hc h4 h5r h6 hi hB hks hm hw1 hl1 pu1
      (p := 8) e24 e24 rfl (by decide) (by decide) (fun j hj => by omega) (by simp [Buf.block, hL0])
    rw [hiN, List.take_length] at hks'
    exact .done _ (.inl (leaf_done hpre hS hA hc h5r hm hpc ex1 x1 re1 hB' hks' hlen'
      ((df_leaf hm).trans hdf)))
  · -- a key with bytes: its `malloc`
    have hL0 : (keysOf n)[i].2.1.length ≠ 0 := by
      have : (cZ i).eval ((ll i).envAt k g st.data) = false := hcd.1; rw [cz] at this; simpa using this
    have hk1 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hk1' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hstd := leaf_std hpre hS hA hc h4
    have hb5 : ((ll i).envAt k g st.data).regions[5]? = some (g 20, 544) := rfl
    have hblk5 : ∀ r, 5 ≤ r → ∀ b sz, ((ll i).envAt k g st.data).regions[r]? = some (b, sz) → ∀ j < sz,
        InRegions ([] ++ (Node.mk (g 20) ks []).blocks) (b + BitVec.ofNat 64 j) := fun r hr b sz hb j hj => by
      have : r < 6 := by have := regions_lt (B := (ll i).toCut) (g' := g) hb; have : (ll i).rs.length = 6 := rfl; omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact inRegions_node (by simp [Node.size]; omega)
    have hlive5 : (g 20, 544) ∈ σ.live :=
      (built_live hB (List.mem_append_right _ (by rw [blocks_mk]; exact List.mem_cons_self))).1
    have hnb5 := (built_live hB (List.mem_append_right _ (by rw [blocks_mk]; exact List.mem_cons_self))).2
    have hrt1 : RtOk rt σ0 m0 σ st'.data := rtOk_leaf hC hA hstd hm hw2 wk2 hB.1 fun r hr b sz hb => by
      have : r < 6 := by have := regions_lt (B := (ll i).toCut) (g' := g) hb; have : (ll i).rs.length = 6 := rfl; omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Term.blk_ok hB.1 (by norm_num) hlive5 hnb5
    have hB1 : Built rt σ0 m0 σ st'.data 0 (.mk (g 20) ks []) [] :=
      hB.frame hrt1 hk1' (hm.sameOutside_within hA.wf hw2) fun q hq hin =>
        not_built hB (lim_not_built hpre hS hA hc hl2 hq).1 (lim_not_built hpre hS hA hc hl2 hq).2
          (inRegions_right hin)
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 192 := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ rsp2]
      show ((ll i).envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hstd.frame']
      exact BitVec.add_zero _
    have hrdi : (reg st'.data .rdi).toNat = 8 * (keysOf n)[i].2.1.length := by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi2]
      show (BinOp.apply .mul .W64 (((ll i).envAt k g st.data).load 4 (24 + 24 * i) 8)
        (BitVec.ofNat 64 8)).toNat = _
      rw [l24, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (show (keysOf n)[i].2.1.length * 8 < 2 ^ 64 by
          have := key_size hpre hi hL0; omega)]
      omega
    have hPc := callee_rtPre hC hSr hrsp hk1 hrt1
    refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, (df_leaf hm).trans hdf⟩ rfl
      (σ := σk i) (res := [(.rax, 21)]) (resM := []) (p := 6) (lim := lim2) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st'.data Sr a ∨ False ∨ (st'.data.dmem.get? a).isNone) ok2 ?_)
      fun st2 h => .inr (.inr ⟨_, h⟩)
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    have hown0 : ∀ a, σ.own a → Out 192 [] σ0 S m0 a ∨ Unm m0 a := fun a h =>
      (hB.1.2 a h).elim (fun h => .inl (.inl h)) .inr
    refine ⟨CallEff.of_rtpost hpost hk1 hown0
        (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
        (fun r b sz hr j hj => hk1' _ (hA.wf.mapped r b sz hr j hj))
        (call_apart hC hstd hSr hB hrt1 hrsp hblk5 (fun _ h => h)),
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
        cov2 h)) (fun h => .inr (.inl h)), hdf2, rfl, (keysOf n)[i], ?_⟩
    -- the ghosts after the call
    have g21 : gC (σk i) [(.rax, 21)] [] ((ll i).envAt k g st.data) st2.data 21 = reg st2.data .rax := rfl
    have g20 : gC (σk i) [(.rax, 21)] [] ((ll i).envAt k g st.data) st2.data 20 = g 20 := rfl
    have g22 : gC (σk i) [(.rax, 21)] [] ((ll i).envAt k g st.data) st2.data 22 = (keysOf n)[i].1.ptr := l16
    have g23 : (gC (σk i) [(.rax, 21)] [] ((ll i).envAt k g st.data) st2.data 23).toNat =
        (keysOf n)[i].2.1.length := e24
    have g24 : (gC (σk i) [(.rax, 21)] [] ((ll i).envAt k g st.data) st2.data 24).toNat =
        8 * (keysOf n)[i].2.1.length := by
      show (BinOp.apply .mul .W64 (((ll i).envAt k g st.data).load 4 (24 + 24 * i) 8)
        (BitVec.ofNat 64 8)).toNat = _
      rw [l24, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL64, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (show (keysOf n)[i].2.1.length * 8 < 2 ^ 64 by
          have := key_size hpre hi hL0; omega)]
      omega
    have hkey : (keysOf n)[i]? = some (keysOf n)[i] := List.getElem?_eq_getElem hi
    generalize gC (σk i) [(.rax, 21)] [] ((ll i).envAt k g st.data) st2.data = G at g20 g21 g22 g23 g24 ⊢
    have hown1 : ∀ a, σ1.own a → σ.own a ∨ (st'.data.dmem.get? a).isNone := fun a h =>
      (hpost.2.2.2.2.1 a h).elim .inl fun h => h.elim .inr False.elim
    have hR : ∀ q, (σ.own q ∨ scratch st'.data Sr q ∨ False ∨ (st'.data.dmem.get? q).isNone) →
        ¬InRegions ([] ++ (Node.mk (g 20) ks []).blocks) q := fun q hq hin => by
      obtain ⟨-, hno, hsome⟩ := built_byte hB1 hin
      rcases hq with h | h | h | h
      · exact hno h
      · exact built_not_scratch hC hSr hB1 hrsp hin h
      · exact h
      · rw [Option.isNone_iff_eq_none.mp h] at hsome; cases hsome
    have hrt2 : RtOk rt σ0 m0 σ1 st2.data := rtAt_of_malloc hk1 hpost hrt1
    rw [hrdi] at hal
    rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
    · refine .inl ⟨by rw [g21]; exact h0, hkey, g22, g23, g24, by omega, σ1, ks, hks, ?_⟩
      rw [g20]
      have := built_call hB1 hrt2 hpost.1.2 hown1 hpost.2.2.2.1 hR (ns := []) (by rw [hl]; rfl)
        (fun b hb => by cases hb)
      simpa using this
    · have hnew : NewBlk σ0 m0 σ1 st2.data (reg st2.data .rax) (8 * (keysOf n)[i].2.1.length) :=
        ⟨hH.1, hH.2.1, fun j hj => ⟨((hH.2.2 j hj).1.elim (fun h => hB.1.2 _ h)
          fun h => h.elim (fun h => .inr (unm_of_kept hk1 h)) False.elim), (hH.2.2 j hj).2.1⟩⟩
      refine .inr ⟨by rw [g21]; exact h0, by rw [g21]; exact hal8 3 (by decide) (by rw [show (2 : Nat) ^ 3 = 8 from rfl]; omega),
        hkey, g22, g23, g24, by omega, σ1, ks, hks, ?_⟩
      rw [g20, g21]
      have := built_call hB1 hrt2 hpost.1.2 hown1 hpost.2.2.2.1 hR
        (ns := [(reg st2.data .rax, 8 * (keysOf n)[i].2.1.length)]) hl
        (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hnew)
      simpa using this


/-- `KeyAt` in memory where the copy is kept. -/
theorem KeyAt.mono {key : Buf × List Nat × E} {xs : List (BitVec 64 × Nat)} {d d' : MachineData} {i : Nat}
    (h : KeyAt rt σ0 m0 n i g d key xs)
    (hB : ∀ σ t, Built rt σ0 m0 σ d 0 t xs → Built rt σ0 m0 σ d' 0 t xs) :
    KeyAt rt σ0 m0 n i g d' key xs := by
  obtain ⟨h1, h2, h3, h4, h5, σ, ks, hks, hb⟩ := h
  exact ⟨h1, h2, h3, h4, h5, σ, ks, hks, hB σ _ hb⟩

/-- **After key `i`'s `malloc`**: a null buffer stops at `handle_error`; else `lq i`. -/
theorem lk_gen (hp : Placed code k) {i : Nat}
    {S0 S1 : SState}
    (hw : run code jt cuts (lk i).i (lk i).S = some
      [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0), true)], S0,
          .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 285⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0), false)], S1, .at 174⟩])
    (ok1 : edgeOk2 [] (lk i) (lq i) 6 S1 [] = true) (hw1 : writesWithin S1 [] = true)
    (cov1 : ((lk i).dirty ++ []).all (covered [] [] (lk i) (lq i)) = true)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk i) (Pk rt σ0 m0 0 n i) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq i) (Pq rt σ0 m0 0 n i) g' st') st := by
  obtain ⟨hdf, -, key, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · have h0 : g 21 ≠ 0 := fun h => by
      have := (zero_test (.var 21) hc.1).mpr h
      cases this
    obtain ⟨-, h8, hK⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf hw1) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next (B := lq i) hm hpc ok1 (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov1 h)) .inr)
      ⟨(df_leaf hm).trans hdf, rfl, key, h0, h8, hK.mono fun σ t hb =>
        hb.frame (hb.1.frame (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim)
          (fun _ _ _ _ h => h)) hk (R := fun _ => False) (fun a _ => hsame a) fun _ h => h.elim⟩⟩)


/-- **The key's `memcpy`** into its new buffer: then `lc i`, the buffer holding the key. -/
theorem lq_gen (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 0 par n m0) {i : Nat} {S0 : SState}
    (hw : run code jt cuts (lq i).i (lq i).S = some [⟨[], S0, .call "memcpy" 179⟩])
    (hc : Std0 (lq i) = true) {lim : List (Nat × Nat × Nat)} (hw0 : writesWithin S0 lim = true)
    (hl : LimFR lim = true) (wk : WriteOk 5 [1] (lq i) lim = true) (lo : LimOk (lq i) lim = true)
    (ok : callOk2 [] [] [] (lq i) (lc i) 6 S0 lim [] [] = true)
    (cov : ((lq i).dirty ++ lim ++ []).all (covered [] (exOf [] []) (lq i) (lc i)) = true)
    (rsp0 : S0.reg .rsp = some (.ptr 0 0)) (rdi0 : S0.reg .rdi = some (.var 21))
    (rsi0 : S0.reg .rsi = some (.var 22)) (rdx0 : S0.reg .rdx = some (.var 24))
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lq i) (Pq rt σ0 m0 0 n i) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc i) (Pc rt σ0 m0 0 n i) g' st') st := by
  have hS : 192 ≤ S := by omega
  have hC := ctx hpre hS
  have h4 : (lq i).rs[4]? = some (4, 544) := rfl
  have hstd := leaf_std hpre hS hA hc h4
  obtain ⟨hdf, -, key, h0, h8, hkey, h22, h23, h24, hL, σ, ks, hks, hB⟩ := hA.p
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
  have hxin : (g 21, 8 * L) ∈ [(g 21, 8 * L)] ++ (Node.mk (g 20) ks []).blocks := List.mem_cons_self
  obtain ⟨hlive, hnb⟩ := built_live hB hxin
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1' : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hb5 : ((lq i).envAt k g st.data).regions[5]? = some (g 20, 544) := rfl
  have hlive5 := (built_live hB (List.mem_append_right _ (by rw [blocks_mk]; exact List.mem_cons_self))).1
  have hnb5 := (built_live hB (List.mem_append_right _ (by rw [blocks_mk]; exact List.mem_cons_self))).2
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw0 wk hB.1 fun r hr b sz hb => by
    have : r < 6 := by have := regions_lt (B := (lq i).toCut) (g' := g) hb; have : (lq i).rs.length = 6 := rfl; omega
    obtain rfl : r = 5 := by omega
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact Term.blk_ok hB.1 (by norm_num) hlive5 hnb5
  have hB1 : Built rt σ0 m0 σ st1.data 0 (.mk (g 20) ks []) [(g 21, 8 * L)] :=
    hB.frame hrt1 hk1' (hm.sameOutside_within hA.wf hw0) fun q hq hin =>
      not_built hB (lim_not_built hpre hS hA hc hl hq).1 (lim_not_built hpre hS hA hc hl hq).2
        (inRegions_right hin)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp0]
    show ((lq i).envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstd.frame']
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = g 21 := hm.regs .rdi _ rdi0
  have hrsi : reg st1.data .rsi = key.1.ptr := (hm.regs .rsi _ rsi0).trans h22
  have hrdx : (reg st1.data .rdx).toNat = 8 * L := by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]; exact h24
  -- the source's buffer at the call
  have hsrc1 : ∀ j < 8 * L, st1.data.dmem.get? (key.1.ptr + BitVec.ofNat 64 j) =
      m0.dmem.get? (key.1.ptr + BitVec.ofNat 64 j) := fun j hj =>
    mine_leaf hC hA (std0_dirty hc) hm hw0 lo (hsb j hj)
  have hnew1 := hnb.kept hk1'
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨?_, callee_stackOk hC hSr hrsp hk1, (df_leaf hm).trans hdf⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨callee_stackOk hC (by omega) hrsp hk1, hnew1.1, fun j hj => by rw [hsrc1 j hj]; exact (hsb j hj).1,
      hnew1.2.1, hsnw, apart_of_new (by omega) (fun j hj => (hnew1.2.2 j hj).1) (by omega)
        fun j hj => ⟨(hsb j hj).1, (hsb j hj).2.1⟩, ?_⟩
    rw [hrsp]
    exact apart_of_new (by omega) (fun j hj => (hnew1.2.2 j hj).1) (by decide) fun j hj =>
      ⟨(frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).1,
        (frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).2.1⟩
  -- the copy's blocks and the new buffer are apart
  have hok1 := built_ok hB1
  have hap : ∀ b ∈ (Node.mk (g 20) ks []).blocks, Apart (g 21) (8 * L) b.1 b.2 := fun b hb =>
    (List.pairwise_cons.mp hok1.1).1 b hb
  have hnwx : NoWrap (g 21) (8 * L) := hok1.2 _ List.mem_cons_self
  have hblk5 : ∀ r, 5 ≤ r → ∀ b sz, ((lq i).envAt k g st.data).regions[r]? = some (b, sz) → ∀ j < sz,
      InRegions ([(g 21, 8 * L)] ++ (Node.mk (g 20) ks []).blocks) (b + BitVec.ofNat 64 j) :=
    fun r hr b sz hb j hj => by
      have : r < 6 := by have := regions_lt (B := (lq i).toCut) (g' := g) hb; have : (lq i).rs.length = 6 := rfl; omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact inRegions_right (inRegions_node (by simp [Node.size]; omega))
  have hnotx : ∀ q, InRange (g 21) (8 * L) q → ¬InRegions (Node.mk (g 20) ks []).blocks q :=
    fun q hq ⟨b, hb, hr⟩ => not_apart_of hq hr hnwx (hok1.2 b (List.mem_append_right _ hb)) (hap b hb)
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (σ := []) (res := []) (resM := []) (p := 6)
    (lim := lim) (clim := []) (cp := []) (Rc := fun a => scratch st1.data Sr a ∨ InRange (g 21) (8 * L) a)
    ok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨⟨dd, ⟨_, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside st1.data.dmem st2.data.dmem
      (fun a => scratch st1.data Sr a ∨ InRange (g 21) (8 * L) a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hrt2 : RtOk rt σ0 m0 σ st2.data := hrt1.frame hfr hkept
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
        obtain ⟨j, hj, rfl⟩ := addr_of_range (b := g 21) (a := a) (n := 8 * L) (by omega) (by omega)
        exact (hnew1.2.2 j hj).2 ho)
    (fun l hl t ht hr => hr.elim
      (fun hs => hC.pre.2.2.2.2.2 l hl t ht (callee_out hC hSr hrsp hs).2.2)
      fun hr => (Term.blk_ok hrt1 (by omega) hlive hnew1).2.1 l hl t ht hr)
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha),
      fun a ha => ha.elim (fun h => .inl (callee_out hC hSr hrsp h).1)
        fun h => (new_byte hnew1 h).elim (fun h => .inl (.inl h)) .inr,
      fun r b sz hr j hj hrc => ?_, hkept, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) cov h))
      (fun h => .inr (.inl h)),
    hdf2, rfl, key, h0, h8, ⟨hkey, h22, h23, h24, hL, σ, ks, hks,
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
      · have : r < 6 := by have := regions_lt (B := (lq i).toCut) (g' := g) hr; have : (lq i).rs.length = 6 := rfl; omega
        obtain rfl : r = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hnotx _ h (inRegions_node (by simp [Node.size]; omega))
  · -- the buffer holds the key
    have hs1 : ∀ j (hj : j < key.2.1.length), UsizeAt st1.data.dmem (off key.1.ptr (8 * j)) key.2.1[j] :=
      fun j hj => UsizeAt.of_eq (hxs j hj) fun u hu => by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hsrc1 _ (by omega)
    intro j hj
    refine UsizeAt.of_eq (usizes_copy hs1 hby j hj) fun u hu => hsd _ fun hs => ?_
    refine built_not_scratch hC hSr hB1 hrsp (a := off (g 21) (8 * j) + BitVec.ofNat 64 u) ?_ hs
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRegions_left ⟨_, List.mem_cons_self, inRange_add (by omega)⟩


/-- **After the key's `memcpy`**: the key appended, then key `i + 1` or the return. -/
theorem lc_gen (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S) {i : Nat}
    {S0 S1 : SState}
    (hw : run code jt cuts (lc i).i (lc i).S = some [⟨[(cN i, true)], S0, .at 163⟩,
      ⟨[(cN i, false)], S1, .ret (.var 16)⟩])
    (hc : Std0 (lc i) = true) {lim0 lim1 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 [] (lc i) (ll (i + 1)) 6 S0 lim0 = true)
    (cov0 : ((lc i).dirty ++ lim0).all (covered [] [] (lc i) (ll (i + 1))) = true)
    (hw0 : writesWithin S0 lim0 = true) (hl0 : LimPush i lim0 = true)
    (pu0 : PushOk i (.var 23) (.var 21) (.var 23) S0 = true)
    (ex1 : exitOk 192 (lc i).toCut S1 (.var 16) lim1 = true) (x1 : ExOk (lc i) lim1 = true)
    (hw1 : writesWithin S1 lim1 = true) (hl1 : LimPush i lim1 = true)
    (pu1 : PushOk i (.var 23) (.var 21) (.var 23) S1 = true) (re1 : ResOk (i + 1) S1 = true)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc i) (Pc rt σ0 m0 0 n i) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (i + 1)) (Pl rt σ0 m0 0 n (i + 1)) g' st') st := by
  have h4 : (lc i).rs[4]? = some (4, 544) := rfl
  have h5r : (lc i).rs[5]? = some (20, 544) := rfl
  have h6 : (lc i).rs.length = 6 := rfl
  obtain ⟨hdf, -, key, h0, h8, ⟨hkey, -, h23, -, hL, σ, ks, hks, hB⟩, hbuf⟩ := hA.p
  have hik : i < (keysOf n).length := (List.getElem?_eq_some_iff.mp hkey).1
  have hkk : (keysOf n)[i] = key := (List.getElem?_eq_some_iff.mp hkey).2
  subst hkk
  obtain ⟨-, -, l538, hl11, -, -⟩ := src_loads hpre hS hA hc h4 hik
  have cn : (cN i).eval ((lc i).envAt k g st.data) = decide (i + 1 < (keysOf n).length) :=
    cond_next (by omega) (by omega) l538
  have hok := built_ok hB
  have hnwx : NoWrap (g 21) (8 * (keysOf n)[i].2.1.length) := hok.2 _ List.mem_cons_self
  have hap : Apart (g 21) (8 * (keysOf n)[i].2.1.length) (g 20) 544 :=
    (List.pairwise_cons.mp hok.1).1 _ (by rw [blocks_mk]; exact List.mem_cons_self)
  have hnw5 : NoWrap (g 20) 544 := hok.2 _ (List.mem_append_right _ (by rw [blocks_mk]; exact List.mem_cons_self))
  have hnb := (built_live hB (List.mem_cons_self)).2
  -- the key's buffer across a leaf's writes
  have hkeep : ∀ {Sy : SState} {st' : MachineState}, Match ((lc i).envAt k g st.data) Sy st'.data →
      ∀ {lim : List (Nat × Nat × Nat)}, writesWithin Sy lim = true → LimPush i lim = true →
      ∀ j (hj : j < (keysOf n)[i].2.1.length), UsizeAt st'.data.dmem (off (g 21) (8 * j)) (keysOf n)[i].2.1[j] := by
    intro Sy st' hm lim hw hl j hj
    refine UsizeAt.of_eq (hbuf j hj) fun u hu => (hm.sameOutside_within hA.wf hw) _ fun hq => ?_
    have hx : InRange (g 21) (8 * (keysOf n)[i].2.1.length) (off (g 21) (8 * j) + BitVec.ofNat 64 u) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add (by omega)
    rcases push_cases hpre hS hA hc rfl hnw5 hl hq with ⟨hm0, ho⟩ | hw5
    · rcases new_byte hnb hx with h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm0; cases hm0
    · obtain ⟨w, hw', hr⟩ := hw5
      have hwin : w.1 + w.2 ≤ 544 := by
        simp only [appendW, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega
      exact not_apart_of hx (inRange_sub hr hwin (by decide)) hnwx hnw5 hap
  have hxs : [(g 21, 8 * (keysOf n)[i].2.1.length)].Perm
      ((⟨(keysOf n)[i].2.1.length, g 21⟩ : Buf).block 8) := by
    simp [Buf.block, show (keysOf n)[i].2.1.length ≠ 0 by omega]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have hiN : i + 1 < (keysOf n).length := by
      have : (cN i).eval ((lc i).envAt k g st.data) = true := hcd.1; rw [cn] at this; simpa using this
    obtain ⟨ks', hks', -, hB'⟩ := push_next hpre hS hA hc h4 h5r h6 hik hB hks hm hw0 hl0 pu0
      h23 h23 rfl h0 h8 (hkeep hm hw0 hl0) hxs
    exact .done _ (.inr ⟨_, hA.next (B := ll (i + 1)) hm hpc ok0 (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cov0 h)) .inr)
      ⟨(df_leaf hm).trans hdf, rfl, hiN, σ, ks', hB', hks'⟩⟩)
  · have hiN : i + 1 = (keysOf n).length := by
      have : (cN i).eval ((lc i).envAt k g st.data) = false := hcd.1; rw [cn] at this; simp at this; omega
    obtain ⟨ks', hks', hlen', hB'⟩ := push_next hpre hS hA hc h4 h5r h6 hik hB hks hm hw1 hl1 pu1
      h23 h23 rfl h0 h8 (hkeep hm hw1 hl1) hxs
    rw [hiN, List.take_length] at hks'
    exact .done _ (.inl (leaf_done hpre hS hA hc h5r hm hpc ex1 x1 re1 hB' hks' hlen'
      ((df_leaf hm).trans hdf)))

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
