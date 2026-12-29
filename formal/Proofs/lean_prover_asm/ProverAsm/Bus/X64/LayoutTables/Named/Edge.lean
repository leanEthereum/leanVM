module

public import ProverAsm.Bus.X64.LayoutTables.Named.Loop

/-!
# `named`: a name's slot filled, then the next name or the return

A leaf that fills name `j`'s slot (the empty name's at `lh`, a copied name's at `lc`) keeps the copies so far and
adds the slot's string (`push_made`). It then goes to the loop's head at name `j + 1` (`head_next`, under `σH`:
the next `&str`, slot and index), its dirty slot the heap's (`cov_loop`), or returns (`exit_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Out Hp WriteOk ExOk)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote add_eq)

set_option Elab.async false

@[expose] public section

/-- The edge to the loop's head at the next name: the next `&str`, slot and index. -/
def σH : List (Nat × Sym) :=
  [(21, .bin .add .W64 (.var 21) (.lit 16)), (22, .bin .add .W64 (.var 22) (.lit 24)),
    (23, .bin .add .W64 (.var 23) (.lit 1))]

/-- `testq` with `js`: the branch is taken when the word's top bit is set. -/
theorem msb_test [Kraken.Labels] {env : Env} {x : Sym} {L : Nat} (hx : x.eval env = BitVec.ofNat 64 L)
    (hL : L < 2 ^ 64) : (SBool.msb .W64 (.bin .and .W64 x x)).eval env = decide (2 ^ 63 ≤ L) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self,
    BitVec.msb_eq_decide, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]

/-- `cmpq %r14, 8(%rsp)` after `incq %r14`: the names' count is the index plus one. -/
theorem last_test [Kraken.Labels] {env : Env} {a b : BitVec 64} {n i : Nat} (ha : a.toNat = n) (hb : b.toNat = i)
    (hi : i + 1 < 2 ^ 64) (h3 : env.vars 3 = a) (h23 : env.vars 23 = b) :
    (SBool.not (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 23) (.lit 1)))).eval env = !decide (n = i + 1) := by
  show (!(CmpOp.apply .eq .W64 (env.vars 3) (BinOp.apply .add .W64 (env.vars 23) (BitVec.ofNat 64 1)))) = _
  rw [eq64, add_eq, h3, h23]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_add, ha, hb,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hi]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cs : List String} {ps : List (BitVec 64)}
  {m0 : MachineData} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {ret : Nat}
  {g : Nat → BitVec 64}

/-- **The next name's place** under `σH`. -/
theorem pos_next {c : Cut2} {d : MachineData} {kk : Nat} {j : Nat} (hpos : Pos m0 cs j g)
    (hj1 : j + 1 < cs.length) (hn : cs.length < 2 ^ 64) : Pos m0 cs (j + 1) (gOf σH (c.envAt kk g d)) := by
  obtain ⟨-, h23, h21, h22, h0, h8⟩ := hpos
  refine ⟨hj1, ?_, ?_, ?_, h0, h8⟩
  · show (BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 1)).toNat = j + 1
    rw [add_eq, BitVec.toNat_add, h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  · show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 16) = _
    rw [add_eq, h21, addr_add, show 16 * j + 16 = 16 * (j + 1) by omega]
  · show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 24) = _
    rw [add_eq, h22, addr_add, show 24 * j + 24 = 24 * (j + 1) by omega]
    rfl

/-- **A loop cut's dirty ranges and a leaf's writes at the next cut**: a frame byte in its frame's range, a slot's
byte the heap's. -/
theorem cov_loop (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {g' : Nat → BitVec 64} (hg : Bases m0 g)
    (hg' : Bases m0 g') {j : Nat} (hpos : Pos m0 cs j g) {σ : RtState} {d : MachineData}
    (hbuf : NewBlk σ0 m0 σ d (g 20) (24 * cs.length)) {lim : List (Nat × Nat × Nat)}
    (hl : LimFS ((mk i regs words ret).dirty ++ lim) = true) {B : Cut2} (hB0 : B.rs[0]? = some (17, 88))
    (hBd : (0, 0, 80) ∈ B.dirty) {d1 d2 : MachineData} :
    ∀ a, InLim ((mk i regs words ret).envAt k g d1) ((mk i regs words ret).dirty ++ lim) a ∨ Hp σ0 m0 g a →
      InLim (B.envAt k g' d2) B.dirty a ∨ Hp σ0 m0 g' a := by
  obtain ⟨hS0, hS1⟩ := (ctx hpre hS).stack
  have hslot := slot_newBlk hpos hbuf
  rintro a (ha | ha)
  · rcases lim_cases hpre hS hg hl ha with ⟨h1, h2⟩ | ⟨t, ht, rfl⟩
    · have h17 : (g' 17).toNat = (rspOf m0).toNat - 80 := by rw [hg'.1, rsp_sub (by omega)]
      exact .inl ⟨(0, 0, 80), hBd, g' 17, 88,
        by show (B.regions g')[0]? = _; rw [Cut.regions_get, hB0]; rfl, by dsimp only; omega,
        by dsimp only; omega⟩
    · exact .inr (hslot.2.2 t ht).1
  · exact .inr ha

/-- **A slot filled**: the copies so far and the string in name `j`'s slot, its block the spare one. -/
theorem push_made (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own)) {j : Nat}
    (hpos : Pos m0 cs j g) {σ : RtState} {names : List Buf} {xs : List (BitVec 64 × Nat)}
    (hB : Made rt σ0 m0 cs σ st.data (g 20) names xs) (hn : names.length = j) {Sy : SState}
    {st' : MachineState} (hm : Match ((mk i regs words ret).envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hwk : WriteOk 5 [1] (mk i regs words ret) lim = true) (hl : LimFR lim = true) {nb : Buf}
    (hstr : StringAt st'.data.dmem (off (g 20) (24 * j)) nb (cs[j]'hpos.1)) (hxs : xs.Perm (nb.block 1)) :
    Made rt σ0 m0 cs σ st'.data (g 20) (names ++ [nb]) [] := by
  have hbuf := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2
  have hrt := rt_leaf hpre hS hA hpos hB.1 hbuf hm hw hwk
  have hR : ∀ p, InLim ((mk i regs words ret).envAt k g st.data) lim p → ¬InRegions (kept (g 20) names) p :=
    fun p hp => lim_kept hpre hS (base0 hA mk_nstd) hpos hB hn hl hp
  subst hn
  exact hB.push hrt (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) hR hpos.1 hstr hxs

/-- **To the loop's head at the next name.** -/
theorem head_next (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own)) {j : Nat}
    (hpos : Pos m0 cs j g) (hj1 : j + 1 < cs.length) {Sy : SState} {st' : MachineState}
    (hm : Match ((mk i regs words ret).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lh.i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σH (mk i regs words ret) lh 4 Sy lim = true)
    (hl : LimFS ((mk i regs words ret).dirty ++ lim) = true) {σ : RtState} {names : List Buf}
    (hB : Made rt σ0 m0 cs σ st'.data (g 20) names []) (hn : names.length = j + 1) (hdf : st'.data.df = false) :
    At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs (j + 1))
      (gOf σH ((mk i regs words ret).envAt k g st.data)) st' (rtRel σ0.own) := by
  have hg := base0 hA mk_nstd
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hbuf := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2
  have h63 := (pre_parts hpre).2.2.2.2.2.1
  have hpos' : Pos m0 cs (j + 1) (gOf σH ((mk i regs words ret).envAt k g st.data)) :=
    pos_next hpos hj1 (by omega)
  have hg' : Bases m0 (gOf σH ((mk i regs words ret).envAt k g st.data)) := hg
  exact hA.next hm hpc hok (loop_fresh hpre hS hg' hpos' hk0 hbuf) mk_aliases (fun q hq => by cases hq)
    (cov_loop hpre hS hg hg' hpos hbuf hl rfl (by simp [lh, mk])) ⟨hdf, hpos', σ, names, hn, hB⟩

/-- **The return** from a loop cut, every name copied. -/
theorem exit_leaf (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) (mk i regs words ret) P g st (rtRel σ0.own)) {Sy : SState}
    {st' : MachineState} (hm : Match ((mk i regs words ret).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((mk i regs words ret).envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk 80 (mk i regs words ret).toCut Sy (.var 16) lim = true)
    (hx : ExOk 80 [1] (mk i regs words ret) lim = true) {j : Nat} (hpos : Pos m0 cs j g)
    {σ : RtState} {names : List Buf} (hB : Made rt σ0 m0 cs σ st'.data (g 20) names [])
    (hn : names.length = cs.length)
    (w0 : ∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.var 3, t))
    (w8 : ∀ t < 8, findWrite 1 (8 + t) Sy.mem = some (.var 20, t))
    (w16 : ∀ t < 8, findWrite 1 (16 + t) Sy.mem = some (.var 3, t)) (hdf : st'.data.df = false) :
    Done rt S σ0 cs m0 st' := by
  obtain ⟨hpc', hrsp, hsv, hs⟩ := hA.exit hm hpc hok
  have hg := base0 hA mk_nstd
  have hb1 : ((mk i regs words ret).envAt k g st.data).regions[1]? = some (g 5, 24) := rfl
  have h3 : (g 3).toNat = cs.length := by
    rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have u0 := usize_wrote hm hb1 (by decide) w0
  have u8 := usize_wrote hm hb1 (by decide) w8
  have u16 := usize_wrote hm hb1 (by decide) w16
  have e0 : off (g 5) 0 = g 5 := by simp [off]
  rw [e0] at u0
  rw [hg.2.1] at u0 u8 u16
  exact exit_post hpre hS hA (loop_std hpre hS hg hpos) rfl hx hpc' hrsp hsv hs hB hn (h3 ▸ u0) u8 (h3 ▸ u16)
    hpos.2.2.2.2.1 hpos.2.2.2.2.2 hdf

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
