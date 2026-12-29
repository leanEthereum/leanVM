module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Ret
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Front
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the start

The entry cut (`entry_at`): the frame, `other`'s 24 bytes and the GOT slots, all but the frame read-only.
The world holds at the entry with `self` as it was and no spare block (`world_entry`). The entry reads
`other`'s root and length: both nonzero go to the first entry `o0` with `other`'s root and height,
`self` and the entries left stored; else `other` is empty and the function returns (`entry_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count gOf_some gOf_cut)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 368 (gotLabs syms)

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 368, 376), (reg m0 .rsi, 24), (gotAddr "malloc", 8),
        (gotAddr "memcpy", 8), (gotAddr "free", 8), (gotAddr "memmove", 8)] := by
  show [(g0 m0 17, 376), (g0 m0 4, 24), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8), (g0 m0 21, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 368 := by rw [g0, entryG_low (by decide)]; rfl
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 368 .rsi
  have hl : ∀ j (hj : j < 4), g0 m0 (18 + j) = (Kraken.Labels.label! (gotLabs syms)[j].1).toBitVec :=
    fun j hj => by
      unfold g0 entryG
      rw [dite_eq_left ⟨by omega, by simp [gotLabs, syms]; omega⟩]
      simp only [show 18 + j - 18 = j by omega]
      rfl
  rw [h17, h4, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide)]
  rfl

/-- **A region of the entry other than the frame**: `other`'s bytes or a GOT slot, the function's to
read. -/
theorem entry_mine (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {d : MachineData} {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) (h0 : r ≠ 0) :
    NoWrap b n ∧ 0 < n ∧ ∀ i < n, Mine (xs0 m0 tf) σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hslot : ∀ l ∈ syms, b = gotAddr l → n = 8 →
      NoWrap b n ∧ 0 < n ∧ ∀ i < n, Mine (xs0 m0 tf) σ0 S m0 (b + BitVec.ofNat 64 i) := by
    rintro l hl rfl rfl
    exact ⟨(hrt.2.2.2.2.1.1 _ (syms_runtime hl)).2.1, by decide, fun i hi => got_mine hpre hl hi⟩
  rw [entry_regions] at hr
  match r, hr with
  | 1, hr =>
    cases hr
    exact ⟨(pre_apart hpre).1 _ (List.mem_cons_of_mem _ List.mem_cons_self), by decide,
      fun i hi => other_mine hpre hS (.inl rfl) hi⟩
  | 2, hr => cases hr; exact hslot "malloc" (by simp [syms]) rfl rfl
  | 3, hr => cases hr; exact hslot "memcpy" (by simp [syms]) rfl rfl
  | 4, hr => cases hr; exact hslot "free" (by simp [syms]) rfl rfl
  | 5, hr => cases hr; exact hslot "memmove" (by simp [syms]) rfl rfl

/-- **The entry's environment is well formed**: the frame, apart from the others, read-only. -/
theorem entry_wf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hlo := rsp_sub (x := rspOf m0) (n := 368) (by omega)
  have hfr : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 368, 376) := by
    rw [entry_regions]; rfl
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · by_cases h0 : r = 0
    · subst h0; rw [hfr] at hb; cases hb; rw [hlo]; omega
    · exact (entry_mine hpre hS hb h0).1
  · by_cases h0 : r = 0
    · subst h0; rw [hfr] at hb; cases hb; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
    · exact ((entry_mine hpre hS hb h0).2.2 i hi).1
  · have hr0 : r = 0 := by
      have hlt : r < 6 := by
        have := regions_lt (B := entry.toCut) (g' := g0 m0) hb
        exact this
      have hro' : r ∉ [1, 2, 3, 4, 5] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      omega
    subst hr0
    rw [hfr] at hb
    cases hb
    obtain ⟨hnw, hn, hmine⟩ := entry_mine hpre hS hb' (Ne.symm hne)
    have hap : Apart (rspOf m0 - BitVec.ofNat 64 368) 376 b' n' :=
      apart_of_pt (by decide) hn fun i hi j hj he =>
        (hmine j hj).2.2.1 (he ▸ frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)
    exact hap

/-- `self`'s tree's blocks among the live ones at the entry: the others `rest`. -/
theorem live_split (hpre : AddScaledPre rt S σ0 f g tf tg m0) :
    ∃ rest, σ0.live.Perm (formBlocks tf ++ rest) := by
  obtain ⟨-, -, -, -, -, -, hbl, -, -, -, -, ⟨-, hpw⟩, -⟩ := pre_parts hpre
  have hpw' : (formBlocks tf).Pairwise fun a b => Apart a.1 a.2 b.1 b.2 :=
    hpw.sublist (((List.sublist_append_left _ (formBlocks tg)).trans (List.sublist_cons_self _ _)).trans
      (List.sublist_append_right _ _))
  have hnd := ProverAsm.Bus.X64.LayoutOf.DyingNext.nodup_of_apart hpw'
    (ProverAsm.Bus.X64.LayoutOf.DropForms.formBlocks_pos tf)
  have hsub : (formBlocks tf).Subperm σ0.live := List.subperm_ext_iff.mpr fun b hb => by
    rw [List.count_eq_one_of_mem hnd hb]
    exact List.count_pos_iff.mpr (hbl b (List.mem_append_left _ hb)).1
  obtain ⟨l, hl, hs⟩ := hsub
  obtain ⟨rest, hp⟩ := hs.exists_perm_append
  exact ⟨rest, hp.trans (hl.append_right rest)⟩

/-- **The world at the entry**: `self` as it was, no spare block. -/
theorem world_entry (hpre : AddScaledPre rt S σ0 f g tf tg m0) : World rt σ0 m0 tf σ0 f tf [] m0 := by
  obtain ⟨hrt, hdf, -, hfa, hso, -, -, -, -, -, -, ⟨-, hpw⟩, -⟩ := pre_parts hpre
  obtain ⟨rest, hr⟩ := live_split hpre
  refine ⟨⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl h, HoleKept.refl m0, ⟨rfl, rfl⟩⟩, hdf, hfa, hso,
    ⟨rest, hr, by simpa using hr⟩, fun b hb => .inl (by simpa using hb),
    by simpa using hpw.sublist (((List.sublist_append_left _ (formBlocks tg)).trans
      (List.sublist_cons_self _ _)).trans (List.sublist_append_right _ _)), fun h => .inl h, fun h => ?_, id⟩
  -- a null root: no tree (a tree's root block is not at `0`)
  cases tf with
  | none => exact .inr (.inr rfl)
  | some T =>
    obtain ⟨-, hroot, -⟩ := hfa
    have h0 : T.addr.toNat = 0 := usizeAt_same hroot h
    have hT : (T.addr, Node.size T.edges) ∈ formBlocks (some T) := by
      obtain ⟨a, ks, es⟩ := T
      show _ ∈ (Node.mk a ks es).blocks
      rw [Clone.blocks_mk]; exact List.mem_cons_self
    exact absurd (BitVec.eq_of_toNat_eq h0) (blk_ok hpre (List.mem_append_left _ hT)).2.2.2.2.2

/-- **At the entry.** -/
theorem entry_at (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx hpre hS
  obtain ⟨hrt, hdf, -⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (fun w hw i hi => ?_) (fun r b n hr i hi => ?_) hdf
  · simp only [gotWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hj' : j < (gotLabs syms).length := by simpa [gotLabs] using hj
    show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base (1 + [(4, 24)].length + j) + BitVec.ofNat 64 (0 + i)) = _
    rw [show entry = Cut2.entry 368 [(4, 24)] (gotLabs syms) (gotWords 1 syms) 0 [1, 2, 3, 4, 5] from rfl,
      entry_label_base hj']
    simp only [Nat.zero_add, gotLabs, List.getElem_map]
    exact GotSlots.byte hrt.2.2.2.2.1 (syms_runtime (List.getElem_mem hj)) (by simpa using hi)
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    by_cases h0 : r = 0
    · subst h0
      rw [entry_regions] at hr'
      cases hr'
      exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    · exact ((entry_mine hpre hS hr' h0).2.2 i hi).not_out hC

end

/-! ## The entry's walk -/

/-- `testq; setne` of `x` and of `y`, `andb`, `cmpb $1`: both nonzero. -/
theorem both_nz [Kraken.Labels] {env : Env} (x y a : Sym) :
    (SBool.cmp .eq .W8
      (.bin .merge .W8 (.bin .merge .W8 x
          (.ite (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).not (.lit 1) (.lit 0)))
        (.bin .and .W8 (.bin .merge .W8 x
            (.ite (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).not (.lit 1) (.lit 0)))
          (.bin .merge .W8 a (.ite (SBool.cmp .eq .W64 (.bin .and .W64 y y) (.lit 0)).not (.lit 1) (.lit 0)))))
      (.lit 1)).eval env = (x.eval env != 0 && y.eval env != 0) := by
  by_cases hX : x.eval env = 0#64 <;> by_cases hY : y.eval env = 0#64 <;>
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow
        (show 8 ≤ 64 by decide), hX, hY]

sym_walk wEntry := run code jt cuts entry.i entry.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

/-- **From the entry**: `other` empty returns; else the first entry `o0`. -/
theorem entry_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 f g tf m0 st' ∨ ∃ g',
      At2 k m0 368 Out0 (Hp σ0 m0) o0 (PO0 rt σ0 m0 f g tf tg) g' st' (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  have hC := ctx hpre hS'
  have hA := (entry_at (k := k) hpre hS').toRel (rel := rtRel σ0.own)
  obtain ⟨-, hdf, -, -, -, hg, -⟩ := pre_parts hpre
  have hW := world_entry hpre
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rsi, 24) := by rw [entry_regions]; rfl
  have hld : ∀ {o v : Nat}, UsizeAt m0.dmem (off (reg m0 .rsi) o) v →
      (entry.envAt k (g0 m0) m0).load 1 o 8 = BitVec.ofNat 64 v := fun h =>
    ProverAsm.Bus.X64.LayoutOf.DyingNext.load_usize (by rw [Env.base_eq hb1]; exact h)
  -- `other`'s root and length
  obtain ⟨root, len, hr0, hl16, hlen, hroot, hlt, hlr, hsome⟩ : ∃ root len : Nat,
      (entry.envAt k (g0 m0) m0).load 1 0 8 = BitVec.ofNat 64 root ∧
      (entry.envAt k (g0 m0) m0).load 1 16 8 = BitVec.ofNat 64 len ∧ len = g.terms.length ∧
      root < 2 ^ 64 ∧ len < 2 ^ 64 ∧ (len ≠ 0 → root ≠ 0) ∧
      (root ≠ 0 → ∃ t h, OtherAt m0 g tg t h ∧ root = t.addr.toNat) := by
    cases tg with
    | none =>
      obtain ⟨h0, h16, he⟩ := hg
      exact ⟨0, 0, hld (by simpa [off] using h0), hld h16, by rw [he]; rfl, by decide, by decide,
        fun h => absurd rfl h, fun h => absurd rfl h⟩
    | some t =>
      obtain ⟨h, h0, h8, h16, hn, he⟩ := hg
      have hz : t.addr.toNat ≠ 0 := by
        obtain ⟨s, hs⟩ : ∃ s, (t.addr, s) ∈ formBlocks (some t) := by
          cases t with
          | mk a ks es => exact ⟨Node.size es, by simp [formBlocks, Node.blocks, Node.addr]⟩
        exact fun h0 => (blk_ok hpre (List.mem_append_right _ hs)).2.2.2.2.2 (BitVec.eq_of_toNat_eq h0)
      exact ⟨t.addr.toNat, g.terms.length, hld (by simpa [off] using h0), hld h16, rfl, h0.1, h16.1,
        fun _ => hz, fun _ => ⟨t, h, ⟨rfl, by simpa [off] using h0, h8, h16, hn, he⟩, rfl⟩⟩
  have hcond := both_nz (env := entry.envAt k (g0 m0) m0) (.load 1 16 8) (.load 1 0 8) (.var 2)
  have hx : (Sym.load 1 16 8).eval (entry.envAt k (g0 m0) m0) = BitVec.ofNat 64 len := hl16
  have hy : (Sym.load 1 0 8).eval (entry.envAt k (g0 m0) m0) = BitVec.ofNat 64 root := hr0
  rw [hx, hy] at hcond
  have hnz : ∀ x : Nat, x < 2 ^ 64 → (BitVec.ofNat 64 x != 0) = decide (x ≠ 0) := fun x hx => by
    by_cases h : x = 0
    · subst h; rfl
    · rw [decide_eq_true h, bne_iff_ne, ne_eq]
      exact fun he => h (by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
        exact this)
  rw [hnz _ hlt, hnz _ hroot] at hcond
  have hnot : ∀ (b : SBool) (env : Env), b.not.eval env = !b.eval env := fun _ _ => rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEntry ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- `other` empty: the return
    have hc := hcd.1
    dsimp only at hc
    rw [hnot, hcond] at hc
    have hg0 : g.terms = [] := by
      refine List.eq_nil_of_length_eq_zero (hlen ▸ Classical.byContradiction fun hl0 => ?_)
      simp [hl0, hlr hl0] at hc
    exact .done _ (.inl (ret_done hpre hS' hA rfl hm hpc (lim := [(0, 0, 368)]) (by decide +kernel) (by decide)
      (by decide) (by rw [addScaled_nil hg0]; exact hW)))
  · -- the first entry
    have hc := hcd.1
    dsimp only at hc
    rw [hnot, hcond] at hc
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hl0, hrt0⟩ := hc
    obtain ⟨t, h, ho, rfl⟩ := hsome hrt0
    let σ : List (Nat × Sym) := [(22, .load 1 16 8), (23, .load 1 0 8), (24, .load 1 8 8)]
    let env := entry.envAt k (g0 m0) m0
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    -- `o0`'s regions below `self` are the entry's frame and slots
    have hreg : ∀ r2 < 5, (o0.regions (gOf σ env))[r2]? = env.regions[if r2 = 0 then 0 else r2 + 1]? := by
      intro r2 hr2
      rw [entry_regions]
      match r2, hr2 with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
    have h5 : gOf σ env 5 = reg m0 .rdi := by
      rw [gOf_cut rfl, g0, entryG_low (by decide)]; exact fixedG_reg m0 368 .rdi
    have hself := fun i (hi : i < 24) => hC.xs (reg m0 .rdi + BitVec.ofNat 64 i)
      ⟨_, List.mem_cons_self, Clone.inRange_add hi⟩
    refine .done _ (.inr ⟨_, next_as (B := o0) (σ := σ) (p := 5) (lim := [(0, 0, 368)]) hA hm hpc
      (by decide +kernel) (by decide +kernel) (fun r hr b n hb => ?_) (fun q hq => by simp [o0, mk] at hq)
      (fun q hq => by simp [o0, mk] at hq) ⟨t, h, ⟨ho, ?_, ?_, σ0, tf, ?_⟩, ?_, ?_⟩⟩)
    · -- `self`, born
      have hr5 : r = 5 := by
        have := regions_lt (B := o0.toCut) hb
        have : o0.rs.length = 6 := rfl
        omega
      subst hr5
      have hb' : (some (gOf σ env 5, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      rw [h5, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine ⟨fun i hi => hk.getRt (hself i hi).2.1 (hself i hi).1, (pre_apart hpre).1 _ List.mem_cons_self,
        fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h,
        fun _ i hi => .inl (self_out List.mem_cons_self hi)⟩
      have hr2 : r2 < 5 := by
        have := regions_lt (B := o0.toCut) hb2
        have : o0.rs.length = 6 := rfl
        omega
      rw [hreg r2 hr2] at hb2
      by_cases h0 : r2 = 0
      · subst h0
        simp only [↓reduceIte] at hb2
        rw [entry_regions] at hb2
        cases hb2
        exact apart_of_pt (by decide) (by decide) fun i hi j hj he =>
          (hself i hi).2.2 (he ▸ frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2)
      · simp only [h0, ↓reduceIte] at hb2
        obtain ⟨-, hn2, hmine⟩ := entry_mine hpre hS' hb2 (by omega)
        exact apart_of_pt (by decide) hn2 fun i hi j hj he =>
          (hmine j hj).2.2.2 (he ▸ ⟨_, List.mem_cons_self, Clone.inRange_add hi⟩)
    · show 0 < count t
      unfold count; rw [ho.2.2.2.2.2]; omega
    · rw [gOf_some rfl]
      show (entry.envAt k (g0 m0) m0).load 1 16 8 = _
      rw [hl16, hlen, Nat.sub_zero]
      unfold count; rw [ho.2.2.2.2.2]
    · rw [fk_zero]
      exact world_leaf0 hpre hS' hA rfl hm (lim := [(0, 0, 368)]) (by decide +kernel) (by decide) hW
    · rw [gOf_some rfl]; show env.load 1 0 8 = _; rw [hr0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [gOf_some rfl]; show (env.load 1 8 8).toNat = _
      rw [hld ho.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho.2.2.1.1]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
