module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SearchKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the search's node and its descent

`sn_step`: at a node, the scan's start (`sk 0`): its length and its keys' end. `sd_step`: down the
edge where `findKey` stops, to the child (`sn`), the search's facts one step down (`around_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- A ghost `σ` does not set is the cut's. -/
theorem sv_of_not_mem : ∀ (σ : List (Nat × Sym)) {j : Nat}, (∀ q ∈ σ, q.1 ≠ j) → sv σ j = .var j
  | [], _, _ => rfl
  | (a, b) :: σ, j, h => by
    have hne : j ≠ a := fun e => h (a, b) List.mem_cons_self e.symm
    have ih := sv_of_not_mem σ (j := j) fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold sv at ih ⊢
    simp only [List.lookup, beq_false_of_ne hne]
    exact ih

/-- A cut's regions not read-only are among `ok`, by a check. -/
theorem nro_of_check {B : Cut2} {ok : List Nat}
    (h : (List.range B.rs.length).all (fun r => B.ro.contains r || ok.contains r) = true) :
    ∀ r, r < B.rs.length → r ∉ B.ro → r ∈ ok := fun r hr hro => by
  have := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
  exact this.resolve_left hro

/-- The node's length, zero-extended. -/
abbrev lenS : Sym := .un (.zext .W16) .W32 (.load 6 538 2)

/-- The keys' end: `8 + 24 · len` past the node. -/
abbrev endS : Sym :=
  .bin .add .W64 (.ptr 6 0) (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 lenS (.bin .mul .W64 lenS (.lit 2)))
    (.lit 8)) (.lit 8))

theorem zext16 {x : Nat} (hx : x < 2 ^ 16) :
    UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem keys_end_eq : ∀ L, L ≤ 11 →
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 L)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 + 24 * L) := by decide

/-- The ghosts down an edge: the child (30). -/
abbrev σsd : List (Nat × Sym) := [(30, .loadx 6 544 (.bin .mul .W64 (.var 42) (.lit 8)) 8)]

sym_walk wSn := run code jt cuts (sn 544).i (sn 544).S
sym_walk wSd := run code jt cuts sd.i sd.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **At a node**: the scan's start, its length (40) and its keys' end (41). -/
theorem sn_step (hp : Placed code k)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sn 544) (PSn rt σ0 m0 f g tf tg) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sk 544 0) (PSk rt σ0 m0 f g tf tg 0) g'' st'
          (rtRel σ0.own) ∧
        μ (.sk 0) g'' < μ .sn g') st := by
  obtain ⟨t, h, kk, kb, m, c, T, H, ctx, nd, hs⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wSn ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, next_as hA hm hpc (B := sk 544 0) (σ := [(40, lenS), (41, endS)])
    (p := 7) (lim := []) (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by cases hq) (fun q hq => by cases hq) ?_, mu_loc rfl rfl
        (by simp only [loc, CB]; rw [show gOf [(40, lenS), (41, endS)]
            ((sn 544).envAt k g' st.data) 31 = g' 31 from rfl]; omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  obtain ⟨a, ks, es⟩ := nd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, h30⟩ := id hs
  have hb : ((sn 544).envAt k g' st.data).base 6 = a := by
    rw [Env.base_eq (show ((sn 544).envAt k g' st.data).regions[6]? = some (g' 30, 544) from rfl)]; exact h30
  have hl11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
  have hlen := node_len hn hb rfl
  have e40 : (lenS.eval ((sn 544).envAt k g' st.data)) = BitVec.ofNat 64 ks.length := by
    show UnOp.apply _ _ (((sn 544).envAt k g' st.data).load 6 538 2) = _
    rw [hlen, zext16 (by omega)]
  refine ⟨t, h, kk, kb, m, c, T, H, ctx, .mk a ks es, search_congr hs (by rw [hmem]; rfl) (df_leaf hm)
    fun j h1 h2 => by rw [gOf, sv_of_not_mem _ (by simp; omega)]; rfl, ?_, ?_, ?_, fun j _ hj => absurd hj (by omega)⟩
  · exact Nat.zero_le _
  · show (lenS.eval _).toNat = _
    rw [e40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  · show endS.eval _ = _
    show ((sn 544).envAt k g' st.data).base 6 + BitVec.ofInt 64 0 + BinOp.apply .add .W64 (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (lenS.eval _) (BinOp.apply .mul .W64 (lenS.eval _) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) = _
    rw [e40, hb, keys_end_eq _ hl11, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

/-- **Down an edge** where `findKey` stops without the key: the child, the search's facts one step
down. -/
theorem sd_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) sd (PSd rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sn 544) (PSn rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .sn g'' < μ .sd g') st := by
  obtain ⟨t, h, kk, kb, m, c, T, H, ctx, nd, hl, ⟨σ, xs, hG, hW, hCl, hSp, hH, hAr, hlen, hPS, hn, h30⟩,
    hl0, h31, hf⟩ := hA.p
  have hc : Std0 sd = true := by decide +kernel
  obtain ⟨a, ks, es⟩ := nd
  have hb : (sd.envAt k g' st.data).base 6 = a := by
    rw [Env.base_eq (show (sd.envAt k g' st.data).regions[6]? = some (g' 30, 640) from rfl)]; exact h30
  have hks : Node.keys (.mk a ks es) = ks := rfl
  rw [hks] at hf
  obtain ⟨f1, -, -, -⟩ := findKey_spec m ks
  have hi : (g' 42).toNat < es.length := by
    rw [NodeAt.eq_def] at hn; rw [(hn.2.2.2.2.2 hl0).1]; rw [hf] at f1; simp at f1; omega
  obtain ⟨he, hes, hch⟩ := node_edge hn hb rfl hl0 hi
  have hl11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
  have hT : TermsSorted T.entries := by
    obtain ⟨-, -, -, -, -, hTe⟩ := hW.2.2.1; rw [hTe]; exact hW.2.2.2.1
  obtain ⟨hi', hAr'⟩ := around_step hAr hT hes (by rw [hf])
  have hAr' : Around T m ((.mk a ks es, (g' 42).toNat) :: ctx) es[(g' 42).toNat] := by
    have : ∀ j (hj : j < es.length), j = (findKey m ks).1 → Around T m ((.mk a ks es, j) :: ctx) es[j] := by
      intro j hj e; subst e; exact hAr'
    exact this _ hi (by rw [hf])
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wSd ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf σsd (sd.envAt k g' st.data), ?_,
    mu_loc rfl rfl (by simp only [loc, CB]; rw [show gOf σsd (sd.envAt k g' st.data) 31 = g' 31 from rfl]; omega)⟩,
    trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  -- the child's address, ghost 30 after the edge
  have h30' : gOf σsd (sd.envAt k g' st.data) 30 =
      es[(g' 42).toNat].addr := by
    show (sd.envAt k g' st.data).load 6 (544 + (BinOp.apply .mul .W64 (g' 42) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by omega), Nat.mul_comm, ← he]
  have hg : ∀ j, j ≠ 30 → gOf σsd
      (sd.envAt k g' st.data) j = g' j := fun j hj => by
    rw [gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hblk : (es[(g' 42).toNat].addr, Node.size es[(g' 42).toNat].edges) ∈ formBlocks (some T) := by
    show _ ∈ T.blocks
    rw [← hAr.1]
    refine blocks_plug ctx _ hPS.ok _ (child_blocks hi ?_)
    obtain ⟨ca, cks, ces⟩ := es[(g' 42).toNat]
    exact node_blocks.1
  refine next_as hA hm hpc (B := sn 544) (σ := σsd)
    (p := 6) (lim := []) (by decide +kernel) (by decide +kernel) ?_ (fun q hq => by cases hq)
    (fun q hq => by cases hq) ?_
  · refine fresh_world hpre hS (hA.kept.trans (by rw [hmem]; exact fun _ h => h)) (world_frame hW
      (fun a h => by rw [hmem]; exact h) (R := fun _ => False) (fun a _ => by rw [hmem]; rfl)
      (fun p _ hn => by rw [hmem]; exact hn) (fun _ h => h.elim) (fun _ _ _ _ h => h)
      (by rw [df_leaf hm]; exact hW.2.1)) (by decide +kernel)
      (by rw [hg 17 (by decide)]; exact base17 hA) (by rw [hg 5 (by decide)]; exact (base0 hA hc).2.1)
      (fun r hr hro => by have := nro_of_check (ok := [0, 5]) (by decide +kernel) r hr hro; simpa using this)
      fun r hr b sz hb' => ?_
    have hr6 : r = 6 := by have := regions_lt (B := (sn 544).toCut) hb'; have : (sn 544).rs.length = 7 := rfl; omega
    subst hr6
    rw [show ((sn 544).regions _)[6]? = some (gOf _ (sd.envAt k g' st.data) 30, 544) from rfl, h30',
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨by decide +kernel, by decide +kernel, by decide, _, List.mem_append_left _ hblk, 0,
      by have := size_ge es[(g' 42).toNat].edges; simpa using this, by simp⟩
  · refine ⟨t, h, kk, kb, m, c, T, H, (.mk a ks es, (g' 42).toNat) :: ctx, es[(g' 42).toNat],
      σ, xs, ?_, ?_, ?_, fun b hb => (hSp b hb).kept (by rw [hmem]; exact fun _ h => h), by rw [hmem]; exact hH,
      hAr', ?_, ?_, ?_, h30'⟩
    · obtain ⟨hO, hk, hgk, hus, hlim, hfr, h22⟩ := hG
      exact ⟨hO, hk, hgk, hus, by rw [hg 25 (by decide), hg 26 (by decide), hg 27 (by decide)]; exact hlim,
        by rw [hg 23 (by decide), hg 24 (by decide)]; exact hfr, by rw [hg 22 (by decide)]; exact h22⟩
    · exact world_frame hW (fun a h => by rw [hmem]; exact h) (R := fun _ => False) (fun a _ => by rw [hmem]; rfl)
        (fun p _ hn => by rw [hmem]; exact hn) (fun _ h => h.elim)
        (fun _ _ _ _ h => h) (by rw [df_leaf hm]; exact hW.2.1)
    · obtain ⟨h29, hcw, hxs, h8, ha⟩ := hCl
      rw [Clone, hg 28 (by decide), hg 29 (by decide), hmem]
      exact ⟨h29, hcw, hxs, h8, ha⟩
    · show ctx.length + 1 + (gOf _ (sd.envAt k g' st.data) 31).toNat = H
      rw [hg 31 (by decide)]; omega
    · refine ⟨?_, hi, ?_⟩
      · rw [hg 31 (by decide), h31]; exact shape_of_nodeAt hn
      · rw [hg 31 (by decide), h31]; exact hPS
    · rw [hmem, hg 31 (by decide), show (g' 31).toNat = hl - 1 by omega]
      exact hch

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
