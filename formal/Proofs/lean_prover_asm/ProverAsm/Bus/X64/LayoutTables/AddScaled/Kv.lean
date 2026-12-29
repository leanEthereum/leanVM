module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Entry
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the entry handed out

`kv_step`: the entry `k` at index 33 of node 32 (`kv_entry`): its key's length (29), buffer (38) and
coefficient's limbs (25, 26, 27) loaded, `Got`. An empty key goes to `k0`, its clone the dangling `8`
(28); else `malloc(8 · len)` (37), then `kc1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count nodeBlocks frontEdge kvAt Split Step Step.blk path_split
  gOf_cut mul_eq)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- **An `E` from its limbs' words.** -/
theorem limbs_eq (x : E) : Limbs x (BitVec.ofNat 64 (x.limb 0).lane.toNat) (BitVec.ofNat 64 (x.limb 1).lane.toNat)
    (BitVec.ofNat 64 (x.limb 2).lane.toNat) := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := x
  simp [Limbs, eNew, E.limb]

/-- The entry's offset `24 · idx` from three times the index (34). -/
theorem kv_off {x : BitVec 64} {i : Nat} (hx : x.toNat = 3 * i) (hi : i < 11) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 24 * i := by
  rw [mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide), hx,
    Nat.mod_eq_of_lt (show 3 * i * 8 < 2 ^ 64 by omega)]
  omega

/-- The entry's index times 8 bytes, at `kv`: `3 · idx` words. -/
abbrev ixS : Sym := .bin .mul .W64 (.var 34) (.lit 8)

/-- The ghosts of the entry's coefficient: its limbs (25, 26, 27). -/
abbrev σcoef : List (Nat × Sym) := [(25, .loadx 6 272 ixS 8), (26, .loadx 6 280 ixS 8), (27, .loadx 6 288 ixS 8)]

/-- The ghosts at `k0`: the coefficient, the empty key's length (29), its clone the dangling `8` (28). -/
abbrev σk0 : List (Nat × Sym) := σcoef ++ [(29, .loadx 6 24 ixS 8), (28, .lit 8)]

/-- The ghosts at `malloc(8 · len)`: the coefficient, the key's length (29), `8 · len` (37), its bytes
(38). -/
abbrev σkc1 : List (Nat × Sym) :=
  σcoef ++ [(29, .loadx 6 24 ixS 8), (37, .bin .mul .W64 (.loadx 6 24 ixS 8) (.lit 8)), (38, .loadx 6 16 ixS 8)]

sym_walk wKv := run code jt cuts kv.i kv.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The entry at `kv`**: its key `m` in the buffer `kb`, its coefficient `c`, the words the leaves
load. -/
theorem kv_facts (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    ∃ t h kk kb m c σ n, OtherAt m0 g tg t h ∧ kk < count t ∧ g.terms[kk]? = some (m, c) ∧
      (UsizesAt m0.dmem (off (kvAt t h kk).1 (8 + 24 * (kvAt t h kk).2.2)) kb m ∧
        (kb.cap ≠ 0 → (kb.ptr, 8 * kb.cap) ∈ formBlocks tg)) ∧
      frontEdge t (kk + 1) = (g' 23, (g' 24).toNat) ∧ g' 22 = BitVec.ofNat 64 (count t - kk) ∧
      World rt σ0 m0 tf σ (fk f g kk) n [] st.data ∧ 8 * m.length < 2 ^ 64 ∧
      (Sym.loadx 6 24 ixS 8).eval (kv.envAt k g' st.data) = BitVec.ofNat 64 m.length ∧
      (Sym.loadx 6 16 ixS 8).eval (kv.envAt k g' st.data) = kb.ptr ∧
      (Sym.loadx 6 272 ixS 8).eval (kv.envAt k g' st.data) = BitVec.ofNat 64 (c.limb 0).lane.toNat ∧
      (Sym.loadx 6 280 ixS 8).eval (kv.envAt k g' st.data) = BitVec.ofNat 64 (c.limb 1).lane.toNat ∧
      (Sym.loadx 6 288 ixS 8).eval (kv.envAt k g' st.data) = BitVec.ofNat 64 (c.limb 2).lane.toNat ∧
      (∀ i < 544, Mine (xs0 m0 tf) σ0 S m0 (g' 32 + BitVec.ofNat 64 i)) := by
  have hc : Std0 kv = true := by decide +kernel
  obtain ⟨t, h, kk, ⟨ho, hk, h22, σ, n, hW⟩, hkv, h34, hfe⟩ := hA.p
  have hF := other_front ho hk.le
  obtain ⟨pre, s, post, hsp⟩ := path_split t h kk none hF hk
  have hsp' : Split m0.dmem t h kk pre s post := hsp
  obtain ⟨hsb, hs544, -, -, -⟩ := s_info hF hsp'
  have e1 : (kvAt t h kk).1 = s.addr := by rw [hsp'.2.2.2.1]
  have e2 : (kvAt t h kk).2.2 = s.idx := by rw [hsp'.2.2.2.1]
  have e32 : g' 32 = s.addr := by rw [← e1, hkv]
  have e33 : (g' 33).toNat = s.idx := by rw [← e2, hkv]
  obtain ⟨kv0, hent, hidx, hus, hblk, hes⟩ := kv_entry t h none kk ho.2.2.2.2.1 hk
  rw [e2] at hidx
  have hgk : g.terms[kk]? = some (kv0.2.1, kv0.2.2) := by rw [← ho.2.2.2.2.2]; exact hent
  set env := kv.envAt k g' st.data
  set i := s.idx
  have hix : (ixS.eval env).toNat = 24 * i := kv_off (x := g' 34) (by rw [h34, e33]) hidx
  -- a word of the entry's node
  have hld : ∀ o v, o ≤ 288 → UsizeAt m0.dmem (off s.addr (o + 24 * i)) v →
      (Sym.loadx 6 o ixS 8).eval env = BitVec.ofNat 64 v := fun o v ho' hv => by
    show env.load 6 (o + (ixS.eval env).toNat) 8 = _
    rw [hix]
    exact node_load hpre hS hA hc ho hsb (r := 6) (n := 544) (by rw [show s.blk.1 = g' 32 from e32.symm]; rfl)
      (by have : s.blk.2 = s.size := rfl; omega) hv
  have hhd := hus.1
  rw [e1, e2] at hhd hes
  have hlen := hhd.2.2.1
  have hptr := hhd.2.1
  rw [off_add, show 8 + 24 * i + 16 = 24 + 24 * i by omega] at hlen
  rw [off_add, show 8 + 24 * i + 8 = 16 + 24 * i by omega] at hptr
  have hlimb : ∀ j : Fin 3, UsizeAt m0.dmem (off s.addr (272 + 8 * j.val + 24 * i)) (kv0.2.2.limb j).lane.toNat :=
    fun j => by
      have := esAt_limb hes j
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 272 + 24 * i + 8 * j.val = 272 + 8 * j.val + 24 * i by
        omega] at this
  refine ⟨t, h, kk, kv0.1, kv0.2.1, kv0.2.2, σ, n, ho, hk, hgk, ⟨hus, fun hc => by rw [ho.1]; exact hblk hc⟩, hfe, h22,
      hW, ?_, hld 24 _ (by omega) hlen,
    ?_, hld 272 _ (by omega) (hlimb 0), hld 280 _ (by omega) (hlimb 1), hld 288 _ (by omega) (hlimb 2), ?_⟩
  · -- the key's bytes: none, or a block of the tree
    rcases Nat.eq_zero_or_pos kv0.1.cap with h0 | hp
    · have := hhd.2.2.2.1; omega
    · have hbo := blk_ok hpre (List.mem_append_right _ (show _ ∈ formBlocks tg by rw [ho.1]; exact hblk (by omega)))
      have := hbo.2.2.1
      have hb0 : kv0.1.ptr.toNat ≠ 0 := fun h0 => hbo.2.2.2.2.2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      have := hhd.2.2.2.1
      unfold NoWrap at *
      dsimp only at *
      omega
  · rw [hld 16 _ (by omega) hptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro j hj
    rw [e32]
    exact other_mine hpre hS (.inr (node_blk ho.1 hsb)) (show j < s.size by omega)

/-- **The entry handed out**: an empty key on to `k0`; else `malloc(8 · len)`, then `kc1`. -/
theorem kv_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) k0 (PK0 rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .k0 g'' < μ .kv g') ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kc1 (PKc rt σ0 m0 f g tf tg false) g'' st'
          (rtRel σ0.own) ∧
        μ .kc1 g'' < μ .kv g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 kv = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, σ, n, ho, hk, hgk, hus, hfe, h22, hW, h8m, e29, e38, e25, e26, e27, hmine⟩ :=
    kv_facts hpre hS hA
  set env := kv.envAt k g' st.data
  -- `Got` at the next cut's ghosts
  have hgot : ∀ g'' : Nat → BitVec 64, g'' 22 = g' 22 → g'' 23 = g' 23 → g'' 24 = g' 24 →
      g'' 25 = (Sym.loadx 6 272 ixS 8).eval env → g'' 26 = (Sym.loadx 6 280 ixS 8).eval env →
      g'' 27 = (Sym.loadx 6 288 ixS 8).eval env → Got m0 g tg t h kk kb m c g'' :=
    fun g'' a22 a23 a24 a25 a26 a27 => ⟨ho, hk, hgk, hus, by rw [a25, a26, a27, e25, e26, e27]; exact limbs_eq c,
      by rw [a23, a24]; exact hfe, by rw [a22]; exact h22⟩
  have hlen : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.loadx 6 24 ixS 8) (.loadx 6 24 ixS 8))
      (.lit 0)).eval env = b → (b = true ↔ m.length = 0) := fun b hb => by
    rw [zero_test _ hb, e29]
    constructor
    · intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h0; rw [h0]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKv ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- an empty key: `k0`
    have hm0 : m = [] := List.eq_nil_of_length_eq_zero ((hlen true hcd.1).mp rfl)
    subst hm0
    have hW' := world_leaf hpre hS hA hc hm (lim := [(0, 0, 320)]) (by decide +kernel) rfl hW
    have g29 : gOf σk0 env 29 = 0 := by show (Sym.loadx 6 24 ixS 8).eval env = 0; rw [e29]; rfl
    refine .done _ (.inl ⟨_, next_as hA hm hpc (B := k0) (σ := σk0) (p := 6) (lim := [(0, 0, 320)]) (by decide +kernel)
      (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      ⟨⟨t, h, kk, kb, [], c, σ, n, [], ?_, hW', ⟨by rw [g29]; rfl, fun i hi => absurd hi (by simp), by simp [Buf.block],
        fun _ => rfl,
        by rw [show gOf σk0 env 28 = 8#64 from rfl]; rfl⟩, fun _ hb => by cases hb⟩, g29⟩, mu_rank rfl
            (by simp [Pos.Ok]) (by decide)⟩)
    exact hgot _ (gOf_cut rfl) (gOf_cut rfl) (gOf_cut rfl) rfl rfl rfl
  · -- `malloc(8 · len)`
    have hm0 : m.length ≠ 0 := fun h0 => by have := (hlen false hcd.1).mpr h0; cases this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 320)]) (by decide +kernel) rfl hW
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 368 := rsp_leaf hA hc hm (by decide +kernel)
    have h8 : (BinOp.apply .mul .W64 (BitVec.ofNat 64 m.length) (BitVec.ofNat 64 8)).toNat = 8 * m.length := by
      rw [mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
          (show 8 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show m.length < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hrdi : (reg st1.data .rdi).toNat = 8 * m.length := by
      rw [show reg st1.data .rdi = (Sym.bin .mul .W64 (.loadx 6 24 ixS 8) (.lit 8)).eval env from
        hm.regs .rdi _ (by decide +kernel)]
      show (BinOp.apply .mul .W64 ((Sym.loadx 6 24 ixS 8).eval env) (BitVec.ofNat 64 8)).toNat = _
      rw [e29, h8]
    have hPc := callee_rtPre_rt hC hSr hrsp hk01 hW1.1
    refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; omega, hW1.2.1⟩ rfl (σ := σkc1)
        (res := [(.rax, 39)])
      (resM := []) (p := 6) (lim := [(0, 0, 320)]) (clim := []) (cp := []) (H' := Hp σ0 m0)
      (P' := PKc rt σ0 m0 f g tf tg false)
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone) (by decide +kernel) ?_)
      fun st2 h => .inr ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
    intro st2 ⟨⟨σ', hal⟩, hdf2⟩
    have hpost := hal.1
    have hk12 : KeptRel (rtRel σ.own) st1.data.dmem st2.data.dmem := hpost.keep
    set g'' := gC σkc1 [(.rax, 39)] [] env st2.data
    have hg : ∀ j, j ≠ 39 → g'' j = gOf σkc1 env j := fun j hj =>
      gC_gok σkc1 [(.rax, 39)] [] env st2.data j (by simp [exOf]; omega)
    have g39 : g'' 39 = reg st2.data .rax := rfl
    refine ⟨CallEff.of_rt hpost hk01 hW1.1.2 (fun _ h => .inl (.inl h))
        (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
        (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
        (call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun _ => False) (fun a h => h.elim) fun r h6 b sz hr j hj => by
          obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := kv) (x := 32) (n0 := 544) rfl h6 hr
          have hmn := hmine j hj
          refine ⟨fun ho' => (hW1.1.2 _ ho').elim hmn.2.1 hmn.not_unm, hmn.2.2.1, id⟩),
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 39)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    have hG : Got m0 g tg t h kk kb m c g'' :=
      hgot _ ((hg 22 (by decide)).trans (gOf_cut rfl)) ((hg 23 (by decide)).trans (gOf_cut rfl))
        ((hg 24 (by decide)).trans (gOf_cut rfl)) (hg 25 (by decide)) (hg 26 (by decide)) (hg 27 (by decide))
    have g29 : (g'' 29).toNat = m.length := by
      rw [hg 29 (by decide)]
      show ((Sym.loadx 6 24 ixS 8).eval env).toNat = _
      rw [e29, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g37 : (g'' 37).toNat = 8 * m.length := by
      rw [hg 37 (by decide)]
      show (BinOp.apply .mul .W64 ((Sym.loadx 6 24 ixS 8).eval env) (BitVec.ofNat 64 8)).toNat = _
      rw [e29, h8]
    have g38 : g'' 38 = kb.ptr := by rw [hg 38 (by decide)]; exact e38
    rcases hal.2 with ⟨h0, -⟩ | ⟨hp0, hH, halign, hlive⟩
    · exact ⟨t, h, kk, kb, m, c, hG, g38, g29, g37, by omega, .inl ⟨by rw [g39]; exact h0, rfl⟩⟩
    · -- the new block: spare
      rw [hrdi] at hH halign hlive
      have hnb : NewBlk σ0 m0 σ' st2.data (reg st2.data .rax) (8 * m.length) :=
        newBlk_of_handed_rt hk01 hW1.1.2 hH
      have hdis := hpost.2.2.1.2.1
      unfold LiveDisjoint at hdis
      rw [hlive] at hdis
      have hnl : ∀ b ∈ formBlocks n, b ∈ σ.live := fun b hb => by
        obtain ⟨r, -, hr⟩ := hW1.2.2.2.2.1
        exact hr.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
      have hpw : (formBlocks n ++ [(reg st2.data .rax, 8 * m.length)]).Pairwise
          fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
        refine List.pairwise_append.mpr ⟨by simpa using hW1.2.2.2.2.2.2.1, List.pairwise_singleton _ _,
          fun b hb b' hb' => ?_⟩
        rw [List.mem_singleton.mp hb']
        exact apart_symm ((List.pairwise_cons.mp hdis).1 b (hnl b hb))
      have hW2 := world_post hpre hSr hk01 hW1 hrsp hpost.toFree hal.2.2 hdf2 (G := fun _ => False) (fun a h => h.elim)
        (xs' := [(reg st2.data .rax, 8 * m.length)]) ⟨σ.live, by simp, by rw [hlive]; simp⟩
        (fun b hb => by rw [List.mem_singleton.mp hb]; exact hnb) hpw
      refine ⟨t, h, kk, kb, m, c, hG, g38, g29, g37, by omega, .inr ⟨by rw [g39]; exact hp0,
        by rw [g39]; exact halign 3 (by decide) (by omega), σ', n, by rw [g39]; exact hW2, fun b hb => ?_⟩⟩
      rw [List.mem_singleton.mp hb]
      exact hnb

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
