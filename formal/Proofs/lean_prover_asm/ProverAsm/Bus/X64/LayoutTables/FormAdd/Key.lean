module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Next
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `add`: the entry's key

At `key` the key's buffer (`key_buf`): of capacity `0`, back to `lp` (`key_lp`); else `free` of it, to `fa`
(`key_free`), which jumps back to `lp` (`fa_step`). `MemAt.call` with the buffer as the freed block.
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt FrontAt count restBlocks kvAt load_usize frontAt_congr
  inRange_nat apart_of_mem)
open ProverAsm.Bus.X64.LayoutOf.DropForms (keysFrom keyBufs keysFrom_succ key_at c_load)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

/-- **The iterator at an edge** across a change that keeps its 72 bytes, from the front's live shape at the entry
and the tree's live nodes as at the entry. -/
theorem iter_edge {m0d d d' : DataMem} {it : BitVec 64} {n : Node} {h k : Nat} (hit : IterAt d it (.edge n h k))
    (hw : ∀ i < 72, d'.get? (it + BitVec.ofNat 64 i) = d.get? (it + BitVec.ofNat 64 i))
    (hF : FrontAt m0d h none n k)
    (hag : ∀ b ∈ restBlocks n k, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = m0d.get? (b.1 + BitVec.ofNat 64 i)) :
    IterAt d' it (.edge n h k) := by
  have hu : ∀ {o v : Nat}, o + 8 ≤ 72 → UsizeAt d (off it o) v → UsizeAt d' (off it o) v := fun ho h =>
    UsizeAt.move h fun i hi => by rw [off, addr_add]; exact hw _ (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hit
  exact ⟨h0, UsizeAt.move h1 fun i hi => hw i (by omega), hu (by decide) h2, hu (by decide) h3, hu (by decide) h4,
    hu (by decide) h5, frontAt_congr n hF hag⟩

/-- A word of a node, kept from the entry. -/
theorem node_word {m0d d : DataMem} {b0 : BitVec 64 × Nat}
    (hkeep : ∀ i < b0.2, d.get? (b0.1 + BitVec.ofNat 64 i) = m0d.get? (b0.1 + BitVec.ofNat 64 i)) {o v : Nat}
    (ho : o + 8 ≤ b0.2) (hu : UsizeAt m0d (off b0.1 o) v) : UsizeAt d (off b0.1 o) v :=
  UsizeAt.move hu fun t ht => by rw [off, addr_add]; exact hkeep _ (by omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {gh : Nat → BitVec 64} {st : MachineState}

/-- **A frame byte is in no callee's footprint** (entered at the frame's base): not the runtime's, not its stack,
in no block of the trees, data memory. -/
theorem frame_free (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {S' : Nat} (hSr : S' + 128 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtOk rt (σX σ0 (gone tf tg)) m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk0 : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem d.dmem)
        {G : BitVec 64 → Prop}
    (hG : ∀ p, G p → InRegions (gone tf tg) p) {j : Nat} (hj : j < 136) :
    ¬(σ.own (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j) ∨
      scratch d S' (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j) ∨
      G (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j) ∨
      (d.dmem.get? (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j)).isNone) := by
  have hC := ctx hpre hS
  have hi1 := (frame_in hC (F := 128) hj).1
  have hi2 := (frame_in hC (F := 128) hj).2
  rintro (h | h | h | h)
  · exact frame_not_own hC hrt hi1 hi2 h
  · have := (callee_out hC hSr hrsp h).2.1
    omega
  · obtain ⟨b, hb', hin⟩ := hG _ h
    obtain ⟨-, -, hnw, -⟩ := gone_facts hpre hb'
    obtain ⟨i', hi', he⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
    exact gone_not_stack hpre hb' hi' (he ▸ frame_stack hC hi1 hi2)
  · have := hk0.getRt (frame_ok hC hi1 hi2).2.1 (frame_ok hC hi1 hi2).1
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The key's buffer** `b` at `key`: its capacity and pointer words, its block the first of the keys left, in
the node `b0` (a live block of `other`'s), which holds the key region. -/
theorem key_buf (hpre : FormAddPre rt S σ0 f g tf tg m0) {n : Node} {hh j : Nat}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) key (PKey rt S σ0 f g tf tg m0 n hh j) gh st
        (rtRel (σX σ0 (gone tf tg)).own)) :
    ∃ (b : Buf) (b0 : BitVec 64 × Nat) (σ : RtState) (L : List (BitVec 64 × Nat)),
      MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L st.data ∧
      L.Perm (restBlocks n (j + 1) ++ b.block 8 ++ keysFrom n (j + 1)) ∧
      b0 ∈ L ∧ b0 ∈ formBlocks tg ∧ 544 ≤ b0.2 ∧ (∀ c ∈ b.block 8, c ∈ formBlocks tg ∧ c ≠ b0) ∧
      (key.envAt k gh st.data).load 1 0 8 = BitVec.ofNat 64 b.cap ∧ b.cap < 2 ^ 63 ∧
      (key.envAt k gh st.data).load 1 8 8 = b.ptr ∧
      ∃ X, X < 11 ∧ gh 22 = off b0.1 (8 + 24 * X) := by
  obtain ⟨-, σ, L, hM, htg, hn, hj, hFj, -, -, hL, -, -, hX, h22⟩ := hA.p
  subst htg
  obtain ⟨b, xs, hbk, -, hU⟩ := key_at n hh none j hn hj
  obtain ⟨hj', hjb⟩ := List.getElem?_eq_some_iff.mp hbk
  have hks : keysFrom n j = b.block 8 ++ keysFrom n (j + 1) := by rw [keysFrom_succ hj]; simp only [hjb]
  rw [hks, ← List.append_assoc] at hL
  obtain ⟨sz, hsz, hmem⟩ := kv_node hFj hj (rest_nodup (tg_pairwise hpre) j)
  have hb0L : ((kvAt n hh j).1, sz) ∈ L := hL.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hmem))
  obtain ⟨_, _, Fd, _, _, _, hp, hkeep, _⟩ := id hM
  have hLnd : L.Nodup :=
    (List.nodup_append.mp (hp.nodup_iff.mpr (List.nodup_append.mp (gone_nodup hpre)).2.1)).1
  have hRB := (List.nodup_append.mp (hL.nodup_iff.mp hLnd)).1
  have hk0 := hkeep _ hb0L
  have h1 : (key.envAt k gh st.data).regions[1]? = some (gh 22, 24) := rfl
  obtain ⟨⟨hcap, hptr, -, -, h63, -⟩, -⟩ := hU
  have e : ∀ o, (key.envAt k gh st.data).base 1 + BitVec.ofNat 64 o =
      off (kvAt n hh j).1 (8 + 24 * (kvAt n hh j).2.2 + o) := fun o => by
    rw [Env.base_eq h1, h22, off, off, addr_add]
  refine ⟨b, _, σ, L, hM, hL, hb0L, rest_sub hmem, hsz, fun c hc => ⟨keys_sub (hks ▸ List.mem_append_left _ hc),
    fun he => (List.nodup_append.mp hRB).2.2 _ hmem _ hc he.symm⟩, ?_, h63, ?_, _, hX, h22⟩
  · refine load_usize ?_
    rw [e]
    exact node_word hk0 (by dsimp only; omega) (by rw [Nat.add_zero]; exact hcap)
  · rw [off, off, addr_add] at hptr
    have hw8 := node_word hk0 (by dsimp only; omega) hptr
    rw [← e] at hw8
    rw [load_usize hw8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A key of capacity `0`**: back to `lp`. -/
theorem key_lp (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {n : Node} {hh j : Nat}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) key (PKey rt S σ0 f g tf tg m0 n hh j) gh st
        (rtRel (σX σ0 (gone tf tg)).own))
    {Sy : SState} {st' : MachineState} (hm : Match (key.envAt k gh st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + lp.i)) (hok : edgeOk2 [] key lp 1 Sy [] = true)
    (hcov : (key.dirty ++ []).all (covered [] [] key lp) = true) (hw : writesWithin Sy [] = true)
    (hc : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval (key.envAt k gh st.data) = true) :
    At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) lp (PLp rt S σ0 f g tf tg m0 (.edge n hh (j + 1)) (j + 1))
      (gOf [] (key.envAt k gh st.data)) st' (rtRel (σX σ0 (gone tf tg)).own) := by
  obtain ⟨b, -, σ, L, hM, hL, -, -, -, -, l0, h63, -⟩ := key_buf hpre hA
  rw [c_load l0 (by omega), decide_eq_true_iff] at hc
  have hbl : b.block 8 = [] := by simp [Buf.block, hc]
  rw [hbl, List.append_nil] at hL
  obtain ⟨hdf, -, -, -, htg, hn, hj, -, hF1, hit, -⟩ := hA.p
  obtain ⟨hs0, hM'⟩ := MemAt.leaf0 hpre hS hA hM hm hw
  have hs' : Sit m0.dmem tg (.edge n hh (j + 1)) (j + 1) := .inr ⟨n, hh, htg, hn, .inr ⟨rfl, hF1, hj⟩⟩
  exact hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (σ := []) (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    ⟨(df_leaf hm).trans hdf, σ, L, hM', iter_congr hpre hs' hit (fun i _ => hs0 _) (fun p _ => hs0 p), hs',
      by rw [htg]; exact hL⟩

/-- **`free` of the key's buffer**, of capacity not `0`: to `fa`. -/
theorem key_free (hfree : FreeSpec rt Sr) (hS : formAddStack Sr ≤ S) (hpre : FormAddPre rt S σ0 f g tf tg m0)
    {n : Node} {hh j : Nat}
    (hA : At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) key (PKey rt S σ0 f g tf tg m0 n hh j) gh st
        (rtRel (σX σ0 (gone tf tg)).own))
    {Sy : SState} {st1 : MachineState} (hm : Match (key.envAt k gh st.data) Sy st1.data)
    (hpc : Stop.Ok (key.envAt k gh st.data) k st1 (.call "free" 54))
    (hok : callOk2 [] [] [] key fa 1 Sy [(0, 0, 8)] [] [] = true)
    (hcovd : (key.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) key fa) = true)
    (hrspS : Sy.reg .rsp = some (.ptr 0 0)) (hrdiS : Sy.reg .rdi = some (.load 1 8 8))
    (hc : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval (key.envAt k gh st.data) = false) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) fa
      (PFa rt S σ0 f g tf tg m0 n hh j) gh st2 (rtRel (σX σ0 (gone tf tg)).own)) st1 := by
  have hS128 : 128 ≤ S := by unfold formAddStack at hS; omega
  have hSr : Sr + 128 ≤ S := by unfold formAddStack at hS; omega
  have hC := ctx hpre hS128
  have hstd := std_cut1 hA (by decide +kernel)
  have h0 : (key.envAt k gh st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) := hstd.frame
  obtain ⟨b, b0, σ, L, hM, hL, hb0L, hb0t, hsz, hbt, l0, h63, l8, X, hX, h22⟩ := key_buf hpre hA
  rw [c_load l0 (by omega), decide_eq_false_iff_not] at hc
  have hbl : b.block 8 = [(b.ptr, 8 * b.cap)] := by simp [Buf.block, hc]
  have hbm : (b.ptr, 8 * b.cap) ∈ b.block 8 := by rw [hbl]; exact List.mem_singleton_self _
  obtain ⟨hbt', hne⟩ := hbt _ hbm
  have hbg := tg_gone (tf := tf) hbt'
  have hb0g := tg_gone (tf := tf) hb0t
  obtain ⟨hdf, -, -, -, htg, hn, hj, -, hF1, hit, -⟩ := hA.p
  have hw := callOk2_within hok
  have hkeepF : ∀ a, ¬((rspOf m0).toNat - 128 + 0 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 128 + 8) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha => leaf_frame hpre hS128 hm hA.wf h0 hw ha
  have hoff : ∀ p, ¬scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp' =>
    hkeepF p (not_frame_of_off hpre hS128 (by decide) hp')
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspS]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = b.ptr := by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]; exact l8
  have hrdi0 := objs_offStack hpre rdi_objs
  have hM1 : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L st1.data :=
    MemAt.frame hpre hS128 hM (.inl rfl) (R := scratchRet m0 S) (fun p hp' => hoff p hp') hk1 (fun x hx => .inl hx)
      fun i hi => hoff _ (not_scratchRet_of_apart hrdi0.1 hrdi0.2 hC.stk.1 hC.stk.2.1 hi)
  obtain ⟨-, -, -, hrt1, -⟩ := id hM1
  obtain ⟨-, hmap, hnw, -⟩ := gone_facts hpre hbg
  obtain ⟨-, -, hnw0, -⟩ := gone_facts hpre hb0g
  have hdf1 : st1.data.df = false := (df_leaf hm).trans hdf
  have hD : L.Perm ([(b.ptr, 8 * b.cap)] ++ (restBlocks n (j + 1) ++ keysFrom n (j + 1))) :=
    hL.trans (by rw [hbl, List.append_assoc, List.singleton_append]; exact List.perm_middle)
  refine Eventually.mono (At2.call hA hm hpc (hfree σ (8 * b.cap))
    ⟨freePre_live (callee_rtPre_rt hC hSr hrsp hk0 hrt1)
      (by show (reg st1.data .rdi, 8 * b.cap) ∈ _; rw [hrdi]; exact hM1.live (hD.mem_iff.mpr (by simp)))
      fun i hi h => gone_not_stack hpre hbg hi (by
        rw [show st1.data.regs.get64 .rdi = b.ptr from hrdi] at h
        exact (callee_stack hC hSr hrsp h).1), hdf1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 1) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange b.ptr (8 * b.cap) a ∨
      (st1.data.dmem.get? a).isNone) hok ?_) fun st2 h => h
  rintro st2 ⟨⟨σ', hcase⟩, hdf2⟩
  rw [hrdi] at hcase
  obtain ⟨-, hrp, hlive⟩ := hcase.1.resolve_left fun h => node_ne hpre hbg h.1
  have hg : gC [] [] [] (key.envAt k gh st.data) st2.data = gh := rfl
  rw [hg]
  have hG : ∀ p, InRange b.ptr (8 * b.cap) p → InRegions (gone tf tg) p := fun p h => ⟨_, hbg, h⟩
  have hM2 := MemAt.call hpre hSr (.inl rfl) hM1 hD (D := [(b.ptr, 8 * b.cap)])
    ⟨⟨hrp.1.1, fun a ha => hrp.1.2 a fun h => ha (h.imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩)⟩,
        hrp.2⟩ hcase.2 (Fr := fun _ => False)
    (fun p h => .inr ⟨_, List.mem_singleton_self _, h⟩) (fun _ h => h.elim) (fun _ h => h.elim)
    (by rw [hlive]; rfl) hrsp hk0
  obtain ⟨-, -, -, -, -, -, -, hkeep2, -⟩ := id hM2
  refine ⟨CallEff.of_rt_free hrp hk0 hrt1.2 (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => .inl (.inr (hG a h)))
      (fun r b' n' hr i hi => hk1 _ (hA.wf.mapped r b' n' hr i hi)) (fun r b' n' hr i hi h => ?_),
    nofun, fresh2_none (by decide), nofun, nofun,
    fun a h => h.elim (fun h => .inl (covered_all (σ := []) (ex := exOf [] []) (A := key) (B := fa)
      (fun _ _ => rfl) hcovd h)) (fun h => .inr (.inl h)),
    hdf2, σ', _, hM2, htg, hn, hj, hF1, ?_, List.Perm.refl _⟩
  · -- the cut's regions: the frame and the key, in no byte of `free`'s footprint
    have hr2 : r < 2 := by have := regions_lt hr; simpa [key] using this
    match r, hr2 with
    | 0, _ =>
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact frame_free hpre hS128 hSr hrt1 hrsp hk0 hG hi (h.imp_right (Or.imp_right Or.inl))
    | 1, _ =>
      have hr1 : (key.envAt k gh st.data).regions[1]? = some (gh 22, 24) := rfl
      rw [hr1, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [h22, off, addr_add] at h
      rcases h with h | h | h
      · exact hrt1.1.2.1.1 b0 (hM1.live hb0L) _ (by omega) h
      · exact gone_not_stack hpre hb0g (i := 8 + 24 * X + i) (by omega) (callee_out hC hSr hrsp h).2.2
      · exact not_in_apart (apart_of_mem (tg_pairwise hpre) hb0t hbt' (Ne.symm hne)) hnw0 hnw
          (i := 8 + 24 * X + i) (by omega) h
  · -- the iterator, kept
    refine iter_edge hit (fun i hi => ?_) hF1 fun c hc i hi => hkeep2 c (List.mem_append_left _ hc) i hi
    rw [show itA m0 + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 (8 + i) by
      rw [addr_add]]
    rw [hrp.2.2.2.1 _ (frame_free hpre hS128 hSr hrt1 hrsp hk0 hG (j := 8 + i) (by omega))]
    exact hkeepF _ (by rw [frame_toNat hC (j := 8 + i) (by omega)]; omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
