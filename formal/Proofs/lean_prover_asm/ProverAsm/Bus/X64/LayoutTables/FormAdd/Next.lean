module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Post
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Hand
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `add`: after `dying_next`

At `nx` the handle's node word is `0` exactly when `dying_next` handed out nothing (`nx_step`). Then `other`'s
tree is gone and the return meets `FormAddPost` (`nx_exit`); else the entry's key, in its node, is the region of
`key` (`to_key`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt count restBlocks kvAt c_zero load_usize
  frontAt_congr inRange_nat gOf_some gOf_cut add_eq mul_eq)
open ProverAsm.Bus.X64.LayoutOf.DropForms (keysFrom keyNext keyNext_eval key_at three_of key_off)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

/-- **A region's two aliases**: its base less 8 and its base, from a value `K` 8 below the base. -/
theorem alias_pair [Kraken.Labels] {env : Env} {K : Sym} {r : Nat} (h : env.base r = 8#64 + K.eval env) :
    ∀ q ∈ [(K, r, (-8 : Int)), (Sym.bin .add .W64 (.lit 8) K, r, (0 : Int))],
      q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · dsimp only
    rw [h, BitVec.add_comm 8#64, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide,
      BitVec.add_zero]
  · dsimp only
    rw [h]
    simp only [Sym.eval, add_eq]
    exact (BitVec.add_zero _).symm

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {gh : Nat → BitVec 64} {st : MachineState}

/-- **A leaf that writes nothing** keeps `MemAt`. -/
theorem MemAt.leaf0 (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {c : Cut2}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) c P gh st (rtRel (σX σ0 (gone tf tg)).own)) {σ : RtState}
    {L : List (BitVec 64 × Nat)} (hM : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L st.data) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k gh st.data) Sy st'.data) (hw : writesWithin Sy [] = true) :
    (∀ p, st'.data.dmem.get? p = st.data.dmem.get? p) ∧
      MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L st'.data := by
  have hs : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p =>
    hm.sameOutside_within hA.wf hw p fun ⟨q, hq, _⟩ => by cases hq
  exact ⟨hs, MemAt.frame hpre hS hM (.inl rfl) (R := fun _ => False) (fun p _ => hs p) (hm.kept_ro hA.wf)
    (fun _ h => h.elim) fun i _ => hs _⟩

/-- **The return**: with no block of `other` live, `FormAddPost`. -/
theorem nx_exit (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) nx P gh st (rtRel (σX σ0 (gone tf tg)).own)) {σ : RtState}
    (hM : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) [] st.data) (hdf : st.data.df = false) {Sy : SState}
    {st' : MachineState} (hm : Match (nx.envAt k gh st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (nx.envAt k gh st.data)))
    (hok : exitOk 128 nx.toCut Sy (.var 16) [] = true) (hw : writesWithin Sy [] = true) :
    Done rt S σ0 f g tf tg m0 st' := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hb := base_toNat hpre hS
  have h0 : (nx.envAt k gh st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) :=
    (std_cut1 hA (by decide +kernel)).frame
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  obtain ⟨n, rest, Fd, hrt, h0', h1, hp, -, hF, ⟨hres, hpw⟩, hH, hocc⟩ := (MemAt.leaf0 hpre hS hA hM hm hw).2
  have hsc : ∀ q, InRange (rspOf m0 - BitVec.ofNat 64 S) S q ↔
      (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := fun q => by
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  have hgx : ∀ q, InRegions (xs m0) q → InRange (reg m0 .rdi) 24 q ∨ InRange (reg m0 .rsi) 24 q ∨
      InRange (reg m0 .rdx) 24 q ∨ InRegions (gone tf tg) q := fun q ⟨x, hx, hin⟩ => by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl hin
    · exact .inr (.inl hin)
  refine .inl ⟨e1, e2, σ, n, ⟨saved_rt _ e3 fun _ h => h, hrt.1.1, hrt.1.2.1, e4.mono fun q h => ?_, fun p ho => ?_,
      hrt.1.2.2, hrt.threads⟩, hF,
    ⟨rest, h0', by simpa using h1⟩, fun b hb' => ⟨(hres b hb').1, (hres b hb').2.1, fun i hi => ?_⟩, hpw, hH, hocc,
    forms_not_own hpre hrt, (df_leaf hm).trans hdf, hrt.hole⟩
  · rcases h with ⟨qq, hqq, bb, sz, hbb, hlo, hhi⟩ | ((h | h) | h) | (h | h | h) | h
    · simp only [nx, mk, List.append_nil, List.mem_singleton] at hqq
      subst hqq
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hbb
      obtain ⟨rfl, rfl⟩ := hbb
      dsimp only at hlo hhi
      rw [hb] at hlo hhi
      exact .inr (.inl ((hsc q).mpr ⟨by omega, by omega⟩))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inl (.inr (.inr (.inr h)))))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (hgx q h)))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inl (.inr (.inr (.inr h)))))
    · refine .inr (.inl ?_)
      show InRange _ S q
      unfold InRange at h ⊢
      omega
    · exact .inr (.inr (.inl (hgx q h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt.2 p ho with (h | h) | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl h)
  · obtain ⟨hor, hno, hns⟩ := (hres b hb').2.2 i hi
    refine ⟨?_, hno, hns⟩
    rcases hor with h | h | ⟨c, hc, hin⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨c, List.mem_append_left _ hc, hin⟩)

/-- **The entry's key**, in its node `b0` (a live block of `other`'s of at least 544 bytes): the key region's
facts at `key`. -/
theorem fresh_key (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {d : MachineData}
    {b0 : BitVec 64 × Nat} (hmap : Mapped d.dmem b0.1 b0.2) (hb0 : b0 ∈ gone tf tg)
    (hsz : 544 ≤ b0.2) {X : Nat}
    (hX : X < 11) {g' : Nat → BitVec 64} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128)
    (h22 : g' 22 = off b0.1 (8 + 24 * X)) : Fresh2 m0 d (OutA σ0 S tf tg m0) key g' 1 := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hb := base_toNat hpre hS
  obtain ⟨-, -, hnw, -⟩ := gone_facts hpre hb0
  have hap := (objs_offStack hpre (gone_objs (m0 := m0) hb0)).2
  unfold NoWrap at hnw
  have hkey : ∀ i < 24, off b0.1 (8 + 24 * X) + BitVec.ofNat 64 i = b0.1 + BitVec.ofNat 64 (8 + 24 * X + i) :=
    fun i _ => by rw [off, addr_add]
  have hkt : (off b0.1 (8 + 24 * X)).toNat = b0.1.toNat + (8 + 24 * X) := toNat_add_ofNat _ _ (by omega)
  intro r hr b n hbn
  have hr1 : r = 1 := by
    have := regions_lt hbn
    simp only [key] at this
    simp at this
    omega
  subst hr1
  have hbn' : (g' 22, 24) = (b, n) := by
    have : (key.regions g')[1]? = some (g' 22, 24) := rfl
    rw [this] at hbn
    exact Option.some.inj hbn
  rw [Prod.mk.injEq] at hbn'
  obtain ⟨rfl, rfl⟩ := hbn'
  rw [h22]
  refine ⟨fun i hi => by rw [hkey i hi]; exact hmap _ (by omega), by unfold NoWrap; rw [hkt]; omega,
    fun r2 b2 n2 hne hb2 hro => ?_, fun h => absurd (by decide) h, fun _ i hi => .inl (.inl (.inr ⟨b0, hb0, ?_⟩))⟩
  · have hr2 : r2 = 0 := by
      have := regions_lt hb2
      simp only [key] at this
      simp at this
      rcases hro with hro | hro
      · exact absurd (by decide) hro
      · omega
    subst hr2
    have : (key.regions g')[0]? = some (g' 17, 136) := rfl
    rw [this, Option.some.injEq, Prod.mk.injEq, h17] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    unfold Apart at hap ⊢
    rw [hkt, hb]
    rw [rsp_sub hS0] at hap
    omega
  · rw [hkey i hi, inRange_iff hnw]
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The ghosts at the edge into `key`: the handle's node (19), `3 ·` its index (21), the key's base (22). -/
def σK : List (Nat × Sym) :=
  [(19, .load 0 80 8), (21, .bin .add .W64 (.load 0 96 8) (.bin .mul .W64 (.load 0 96 8) (.lit 2))),
    (22, keyNext (.load 0 80 8) (.load 0 96 8))]

/-- **A live node of `other`'s is not at `0`.** -/
theorem node_ne (hpre : FormAddPre rt S σ0 f g tf tg m0) {b : BitVec 64 × Nat} (hb : b ∈ gone tf tg) :
    b.1 ≠ 0 :=
  (hpre.1.2.2.1.2.2 _ (gone_facts hpre hb).1).2.2.1

/-- **To `key`**: the entry `j` of `other`'s tree `n` handed out. -/
theorem to_key (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S)
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) nx P gh st (rtRel (σX σ0 (gone tf tg)).own)) {Sy : SState}
        {st' : MachineState}
    (hm : Match (nx.envAt k gh st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + key.i))
    (hok : edgeOk2 σK nx key 1 Sy [] = true) (hcov : (nx.dirty ++ []).all (covered σK [] nx key) = true)
    (hw : writesWithin Sy [] = true) (hdf : st.data.df = false) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hM : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L st.data) {fr : Front} {j : Nat}
    (hit : IterAt st.data.dmem (itA m0) fr.step.1) (hh : HandleAt st.data.dmem (outA m0) fr.step.2.1)
    (hs : Sit m0.dmem tg fr j) (hL : L.Perm (fr.step.1.blocks ++ keysOf tg j)) {r : BitVec 64 × Nat × Nat}
    (hr : fr.step.2.1 = some r) :
    ∃ n hh', flen (.edge n hh' (j + 1)) < flen fr ∧ At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) key
      (PKey rt S σ0 f g tf tg m0 n hh' j) (gOf σK (nx.envAt k gh st.data)) st' (rtRel (σX σ0 (gone tf tg)).own) := by
  obtain ⟨n, hh', htg, hn, hj, hFj, hstep, hrkv, hlt⟩ := sit_some hs hr
  subst htg
  rw [hstep] at hit hL hlt
  rw [hr, hrkv] at hh
  obtain ⟨-, -, -, hX, -⟩ := key_at n hh' none j hn hj
  obtain ⟨sz, hsz, hmem⟩ := kv_node hFj hj (rest_nodup (tg_pairwise hpre) j)
  have hb0g : ((kvAt n hh' j).1, sz) ∈ gone tf (some n) := tg_gone (rest_sub hmem)
  have h0 : (nx.envAt k gh st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) :=
    (std_cut1 hA (by decide +kernel)).frame
  have l80 : (nx.envAt k gh st.data).load 0 80 8 = (kvAt n hh' j).1 := by
    rw [load_usize (by rw [Env.base_eq h0]; exact hh.1), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l96 : (nx.envAt k gh st.data).load 0 96 8 = BitVec.ofNat 64 (kvAt n hh' j).2.2 := by
    refine load_usize ?_
    rw [Env.base_eq h0]
    have := hh.2.2
    rwa [show off (outA m0) 16 = rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 96 by rw [off, addr_add]] at this
  have t96 : ((nx.envAt k gh st.data).load 0 96 8).toNat = (kvAt n hh' j).2.2 := by
    rw [l96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e19 : gOf σK (nx.envAt k gh st.data) 19 = (kvAt n hh' j).1 := by rw [gOf_some rfl]; exact l80
  have e21 : (gOf σK (nx.envAt k gh st.data) 21).toNat = 3 * (kvAt n hh' j).2.2 := by
    rw [gOf_some rfl]
    show (BinOp.apply .add .W64 ((nx.envAt k gh st.data).load 0 96 8)
      (BinOp.apply .mul .W64 ((nx.envAt k gh st.data).load 0 96 8) (BitVec.ofNat 64 2))).toNat = _
    rw [add_eq, mul_eq, three_of, t96, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e22 : gOf σK (nx.envAt k gh st.data) 22 = off (kvAt n hh' j).1 (8 + 24 * (kvAt n hh' j).2.2) := by
    rw [gOf_some rfl]
    exact keyNext_eval l80 t96
  have e17 : gOf σK (nx.envAt k gh st.data) 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [gOf_cut rfl]; exact hA.fixed.base_eq
  obtain ⟨hs0, hM'⟩ := MemAt.leaf0 hpre hS hA hM hm hw
  have hb0L : ((kvAt n hh' j).1, sz) ∈ L := hL.mem_iff.mpr (List.mem_append_left _ hmem)
  obtain ⟨-, -, -, hrt', -⟩ := id hM'
  obtain ⟨-, -, -, -, -, -, -, hkeep, -⟩ := id hM
  have hFj1 : FrontAt m0.dmem hh' none n (j + 1) :=
    frontAt_congr n hit.2.2.2.2.2.2 fun b hb i hi =>
      (hkeep b (hL.mem_iff.mpr (List.mem_append_left _ hb)) i hi).symm
  have hs' : Sit m0.dmem (some n) (.edge n hh' (j + 1)) (j + 1) := .inr ⟨n, hh', rfl, hn, .inr ⟨rfl, hFj1, hj⟩⟩
  refine ⟨n, hh', hlt, hA.next hm hpc hok
    (fresh_key hpre hS (b0 := ((kvAt n hh' j).1, sz)) (hrt'.1.2.1.2.2 _ (hM'.live hb0L)).1 hb0g hsz hX e17 e22) ?_
        (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (σ := σK) (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    ⟨(df_leaf hm).trans hdf, σ, L, hM', rfl, hn, hj, hFj, hFj1,
      iter_congr hpre hs' hit (fun i _ => hs0 _) (fun p _ => hs0 p), hL, e19, e21, hX, e22⟩⟩
  intro q hq
  refine alias_pair (K := keyAt) (r := 1) ?_ q hq
  have h1 : (key.envAt k (gOf σK (nx.envAt k gh st.data)) st'.data).regions[1]? =
      some (gOf σK (nx.envAt k gh st.data) 22, 24) := rfl
  have h21 : gOf σK (nx.envAt k gh st.data) 21 = BitVec.ofNat 64 (3 * (kvAt n hh' j).2.2) :=
    BitVec.eq_of_toNat_eq (by rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [Env.base_eq h1, e22]
  unfold keyAt
  rw [eval_mkAdd64, eval_mkBin]
  simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.envAt_vars, e19, h21, mul_eq]
  exact (key_off _ _).symm

sym_walk wNx := run code (jumpTable code) cuts nx.i nx.S

/-- **After `dying_next`**: the return when it handed out nothing, else to the entry's key. -/
theorem nx_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : FormAddPre rt S σ0 f g tf tg m0) {fr : Front}
    {j : Nat} (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) nx (PNx rt S σ0 f g tf tg m0 fr j) gh st
        (rtRel (σX σ0 (gone tf tg)).own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 f g tf tg m0 st' ∨ ∃ n hh' gh',
      flen (.edge n hh' (j + 1)) < flen fr ∧
        At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) key (PKey rt S σ0 f g tf tg m0 n hh' j) gh' st'
            (rtRel (σX σ0 (gone tf tg)).own)) st := by
  obtain ⟨hdf, σ, L, hM, hit, hh, hs, hL⟩ := hA.p
  have h0 : (nx.envAt k gh st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) :=
    (std_cut1 hA (by decide +kernel)).frame
  -- the handle's node word is `0` exactly when nothing was handed out
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 80 8) (.load 0 80 8)) (.lit 0)).eval
      (nx.envAt k gh st.data) = decide (fr.step.2.1 = none) := by
    rw [c_zero]
    rcases hr : fr.step.2.1 with _ | r
    · rw [hr] at hh
      show decide (((nx.envAt k gh st.data).load 0 80 8).toNat = 0) = _
      rw [load_usize (by rw [Env.base_eq h0]; exact hh)]
      rfl
    · obtain ⟨n, hh', htg, -, hj, hFj, -, hrkv, -⟩ := sit_some hs hr
      subst htg
      rw [hr, hrkv] at hh
      obtain ⟨sz, -, hmem⟩ := kv_node hFj hj (rest_nodup (tg_pairwise hpre) j)
      have hne := node_ne hpre (tg_gone (tf := tf) (rest_sub hmem))
      show decide (((nx.envAt k gh st.data).load 0 80 8).toNat = 0) = _
      rw [load_usize (by rw [Env.base_eq h0]; exact hh.1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
      simp only [reduceCtorEq, decide_false, decide_eq_false_iff_not]
      exact fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNx ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- nothing handed out: the return
    have hc : _ = true := hcd.1
    rw [hcond, decide_eq_true_iff] at hc
    obtain ⟨h1, hk⟩ := sit_none hs hc
    rw [h1, hk] at hL
    have hL0 : L = [] := List.Perm.eq_nil (by simpa [Front.blocks] using hL)
    subst hL0
    exact .done _ (.inl (nx_exit hpre hS hA hM hdf hm hpc (by decide +kernel) (by decide +kernel)))
  · -- the entry's key
    have hc : _ = false := hcd.1
    rw [hcond, decide_eq_false_iff_not] at hc
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hc
    obtain ⟨n, hh', hlt, hA'⟩ := to_key hpre hS hA hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hdf hM hit hh hs hL hr
    exact .done _ (.inr ⟨n, hh', _, hlt, hA'⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
