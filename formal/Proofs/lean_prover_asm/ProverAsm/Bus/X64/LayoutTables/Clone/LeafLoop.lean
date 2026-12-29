module

public import ProverAsm.Bus.X64.LayoutTables.Clone.KeyLoop

/-!
# `clone_subtree`: the leaf loop, for any key index

The loop's cuts at key `i`, each from its walk's leaves: `ll i` (an empty key appended, or the
key's `malloc`, `key_malloc`), `lk i` and `lq i` (`key_null`, `key_copy`), `lc i` (the key
appended). The node is the leaf at ghost 20 (`leafK`). The walks are `LeafSteps`', one per `i`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_usize)
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-- The leaf loop's node: the leaf at ghost 20 (its key buffer ghost 21), holding the source's first
`i` keys; the height `h` is `0`. -/
abbrev leafK (h : Nat) (n : Node) (i : Nat) : Copy :=
  ⟨20, 21, 0, fun g t => h = 0 ∧ ∃ ks, t = .mk (g 20) ks [] ∧ ks.map (·.2) = ((keysOf n).take i).map (·.2)⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The source of the leaf loop is a leaf: its block 544 bytes. -/
theorem leaf_size (hpre : ClonePre rt S σ0 0 par n m0) : Node.size (edgesOf n) = 544 := by
  obtain ⟨a, keys, es⟩ := n
  have hes := size_leaf' (pre_parts hpre).2.2.2.2.2.1
  subst hes
  rfl

/-- **Key `i` appended by a leaf** whose key words are `cap`, `ptr`, `len`, and the next cut `ll (i + 1)`
or the return. -/
theorem push_next (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std0 c = true)
    (h4 : c.rs[4]? = some (4, 544)) (h5r : c.rs[5]? = some (20, 544)) (h6 : c.rs.length = 6)
    {i : Nat} (hi : i < (keysOf n).length) {σ : RtState} {ks : List (Buf × List Nat × E)}
    {xs : List (BitVec 64 × Nat)} (hB : Built rt σ0 m0 σ st.data 0 (.mk (g 20) ks []) xs)
    (hks : ks.map (·.2) = ((keysOf n).take i).map (·.2))
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimPush i lim = true)
    {cap ptr len : Sym} (hpush : PushOk i cap ptr len (srcVal i) Sy = true) {p : BitVec 64}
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
    (pu0 : PushOk i (.load 4 (24 + 24 * i) 8) (.lit 8) (.load 4 (24 + 24 * i) 8) (srcVal i) S0 = true)
    (ex1 : exitOk 192 (ll i).toCut S1 (.var 16) lim1 = true) (x1 : ExOk (ll i) lim1 = true)
    (hw1 : writesWithin S1 lim1 = true) (hl1 : LimPush i lim1 = true)
    (pu1 : PushOk i (.load 4 (24 + 24 * i) 8) (.lit 8) (.load 4 (24 + 24 * i) 8) (srcVal i) S1 = true)
    (re1 : ResOk (i + 1) S1 = true)
    (ok2 : callOk2 (σk i) [(.rax, 21)] [] (ll i) (lk i) 6 S2 lim2 [] [] = true)
    (cov2 : ((ll i).dirty ++ lim2 ++ []).all (covered (σk i) (exOf [(.rax, 21)] []) (ll i) (lk i)) = true)
    (hw2 : writesWithin S2 lim2 = true) (hl2 : LimFR lim2 = true) (wk2 : WriteOk 5 [1] (ll i) lim2 = true)
    (rsp2 : S2.reg .rsp = some (.ptr 0 0))
    (rdi2 : S2.reg .rdi = some (.bin .mul .W64 (.load 4 (24 + 24 * i) 8) (.lit 8)))
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll i) (Pl rt σ0 m0 0 n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (i + 1)) (Pl rt σ0 m0 0 n (i + 1)) g' st'
          (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lk i) (Pk (leafK 0 n i) rt σ0 m0 n i) g' st'
          (rtRel σ0.own)) st := by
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
    refine Eventually.mono (key_malloc (K := leafK 0 n i) (A := ll i) (B := lk i) (t := .mk (g 20) ks [])
      hmal hSr hpre
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hA hc
      (by rw [leaf_size hpre]; rfl) rfl rfl rfl rfl rfl hdf rfl hB
      (fun g' hg => ⟨rfl, ks, by rw [hg 20 (by simp) (by simp) (by simp) (by simp)], hks⟩)
      hi hL0 hm hpc ok2 cov2 hw2 hl2 wk2 rsp2 rdi2) fun st2 h => .inr (.inr h)


/-- **After the key's `memcpy`**: the key appended, then key `i + 1` or the return. -/
theorem lc_gen (hp : Placed code k) (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S) {i : Nat}
    {S0 S1 : SState}
    (hw : run code jt cuts (lc i).i (lc i).S = some [⟨[(cN i, true)], S0, .at 163⟩,
      ⟨[(cN i, false)], S1, .ret (.var 16)⟩])
    (hc : Std0 (lc i) = true) {lim0 lim1 : List (Nat × Nat × Nat)}
    (ok0 : edgeOk2 [] (lc i) (ll (i + 1)) 6 S0 lim0 = true)
    (cov0 : ((lc i).dirty ++ lim0).all (covered [] [] (lc i) (ll (i + 1))) = true)
    (hw0 : writesWithin S0 lim0 = true) (hl0 : LimPush i lim0 = true)
    (pu0 : PushOk i (.var 23) (.var 21) (.var 23) (srcVal i) S0 = true)
    (ex1 : exitOk 192 (lc i).toCut S1 (.var 16) lim1 = true) (x1 : ExOk (lc i) lim1 = true)
    (hw1 : writesWithin S1 lim1 = true) (hl1 : LimPush i lim1 = true)
    (pu1 : PushOk i (.var 23) (.var 21) (.var 23) (srcVal i) S1 = true) (re1 : ResOk (i + 1) S1 = true)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (lc i) (Pc (leafK 0 n i) rt σ0 m0 n i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 0 n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll (i + 1)) (Pl rt σ0 m0 0 n (i + 1)) g' st'
          (rtRel σ0.own)) st := by
  have h4 : (lc i).rs[4]? = some (4, 544) := rfl
  have h5r : (lc i).rs[5]? = some (20, 544) := rfl
  have h6 : (lc i).rs.length = 6 := rfl
  obtain ⟨hdf, key, h0, h8, ⟨hkey, -, h23, -, hL, σ, t, ⟨-, ks, rfl, hks⟩, -, hB⟩, hbuf⟩ := hA.p
  change Built rt σ0 m0 σ st.data 0 (.mk (g 20) ks []) [(g 21, 8 * key.2.1.length)] at hB
  change g 21 ≠ 0 at h0
  change (g 21).toNat % 8 = 0 at h8
  change ∀ j (hj : j < key.2.1.length), UsizeAt st.data.dmem (off (g 21) (8 * j)) key.2.1[j] at hbuf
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
