module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Child
public import ProverAsm.Bus.X64.LayoutTables.Clone.KeyLoop
import Elf.X64.Sym.Cfg.RtPost

/-!
# `clone_subtree`: a child's clone, by the contract

A recursive call from a cut `A` of the internal path (`child_call`): its precondition from the cut's
(`child_pre`), the contract at the height minus one (the induction's hypothesis), and at the cut
after it `B` the clone's root, height and count read from the frame's 24 bytes at `o`. The
continuation gets the callee's return as `ClonePost` gives it, with the clone's blocks new.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame

set_option Elab.async false

@[expose] public section

/-- The contract for subtrees at height `h`, the runtime's callees needing `Sr`. -/
def CloneAt [Host] (rt : Runtime) (Sr h : Nat) : Prop :=
  ∀ S σ par n, cloneStack Sr h ≤ S →
    SpecOrStop (Kraken.label! cloneSubtreeLabel) (ClonePre rt S σ h par n) (ClonePost rt S σ h n)

/-- The words of a child's clone at `o` of the frame: its root, height and count, ghosts `j`,
`j + 1`, `j + 2`. -/
def resC (o j : Nat) : List (Nat × Nat × Nat) := [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **A child's clone** from cut `A` (the frame's 24 bytes at `o` its result, child `j` at height
`h - 1`) to `B`: a stop, or `B` with `P'` of the ghosts the continuation gets. -/
theorem child_call (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S) (hh : 0 < h)
    (hpre : ClonePre rt S σ0 h par n m0) {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) (hc : Std0 A = true)
    (h4 : A.rs[4]? = some (4, Node.size (edgesOf n))) (hB5 : B.rs.length = A.rs.length)
    (hal : B.aliases = []) {bd : List (Sym × Nat)} (hbd : B.bounds = bd)
    {σ : RtState} (hrt : RtOk rt σ0 m0 σ st.data) (hsl : ∀ b ∈ σ0.live, b ∈ σ.live)
    (hdf : st.data.df = false)
    (hblk : ∀ r, 5 ≤ r → ∀ b sz, (A.envAt k g st.data).regions[r]? = some (b, sz) → sz < 2 ^ 64 ∧
      GotApart b sz ∧ ∀ i < sz,
        (σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) ∧ ¬σ.own (b + BitVec.ofNat 64 i))
    {j : Nat} (hj : j < (edgesOf n).length)
    {S1 : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S1 st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call cloneSubtreeLabel B.i))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S1 lim = true) (hl : LimFR lim = true)
    (wk : WriteOk 5 [1] A lim = true) (lo : LimOk A lim = true) {o rj : Nat} (ho1 : 8 ≤ o) (ho2 : o + 24 ≤ 192)
    {σc : List (Nat × Sym)}
    (ok : callOk2 σc [] (resC o rj) A B A.rs.length S1 lim [(0, o, o + 24)] [] = true)
    (cov : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (covered σc (exOf [] (resC o rj)) A B) = true)
    (hbdok : ∀ d, ∀ q ∈ bd,
      (q.1.eval (B.envAt k (gC σc [] (resC o rj) (A.envAt k g st.data) d) d)).toNat < q.2)
    (rsp1 : S1.reg .rsp = some (.ptr 0 0)) (rdi1 : S1.reg .rdi = some (.ptr 0 o))
    (rsi1 : S1.reg .rsi = some (.load 4 (544 + 8 * j) 8)) {x : Sym} (rdx1 : S1.reg .rdx = some x)
    (hx : (x.eval (A.envAt k g st.data)).toNat = h - 1)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ (st2 : MachineState) (σ' : RtState) (c : Node) (bs : List (BitVec 64 × Nat)),
      RtOk rt σ0 m0 σ' st2.data → KeptRel (rtRel σ.own) st1.data.dmem st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun p => σ.own p ∨ scratch st1.data (S - 192) p ∨
        ((m0.dmem.get? p).isSome ∧ ¬σ0.own p) ∨
        (st1.data.dmem.get? p).isNone) →
      (∀ p, σ'.own p → σ.own p ∨ (st1.data.dmem.get? p).isNone) →
      NodeAt st2.data.dmem (h - 1) none c → c.entries = (edgesOf n)[j].entries →
      bs.Perm c.blocks → (∀ b ∈ bs, NewBlk σ0 m0 σ' st2.data b.1 b.2) → σ'.live.Perm (bs ++ σ.live) →
      gC σc [] (resC o rj) (A.envAt k g st.data) st2.data rj = c.addr →
      (gC σc [] (resC o rj) (A.envAt k g st.data) st2.data (rj + 1)).toNat = h - 1 →
      (gC σc [] (resC o rj) (A.envAt k g st.data) st2.data (rj + 2)).toNat = count (edgesOf n)[j] →
      st2.data.df = false →
      P' (gC σc [] (resC o rj) (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
        (∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) B P' g' st2 (rtRel σ0.own)) ∨
      AtStop st2) st1 := by
  have hS : 192 ≤ S := by unfold cloneStack at hSr; omega
  have hS' : cloneStack Sr (h - 1) ≤ S - 192 := by
    unfold cloneStack at hSr ⊢
    rw [show h - 1 + 1 = h by omega]
    rw [show 192 * (h + 1) = 192 * h + 192 by ring] at hSr
    omega
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hstd := src_std hpre hS hA hc h4
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1' : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- the source after the leaf: its bytes are the function's to read
  have hsrc : NodeAt st1.data.dmem h par n :=
    nodeAt_congr h (pre_parts hpre).2.2.2.2.2.1 fun p hp => by
      obtain ⟨b, hb, hr⟩ := Classical.byContradiction hp
      have hoff := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1 b (List.mem_cons_of_mem _ hb)
      unfold OffStack NoWrap at hoff
      unfold InRange at hr
      rw [BitVec.toNat_sub] at hr
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := p) (n := b.2) (by omega) (by omega)
      exact mine_leaf hC hA (std0_dirty hc) hm hw lo (src_mine hpre hS hb hi)
  obtain ⟨hlen, hchild⟩ := nodeAt_child hsrc hh
  obtain ⟨hedge, hcn1⟩ := hchild j hj
  -- the leaf's writes are on the frame and the result
  have hR : ∀ q, InLim (A.envAt k g st.data) lim q → (m0.dmem.get? q).isSome ∧ ¬σ0.own q :=
    fun q hq => lim_not_built hpre hS hA hc hl hq
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw wk hrt fun r hr b sz hb =>
    ⟨(hblk r hr b sz hb).1, (hblk r hr b sz hb).2.1, fun i hi => ((hblk r hr b sz hb).2.2 i hi).2⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstd.frame']
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 o = _
    rw [Env.base_eq hstd.frame']
    rfl
  have hrsi : reg st1.data .rsi = (edgesOf n)[j].addr := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi1]
    show (A.envAt k g st.data).load 4 (544 + 8 * j) 8 = _
    have hedge0 := (nodeAt_child (src_at hpre hS hA hc) hh).2 j hj
    rw [src_word hA hpre h4 hedge0.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdx : (reg st1.data .rdx).toNat = h - 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx1]; exact hx
  have hPc := child_pre hpre (S' := S - 192) (by unfold cloneStack at hSr; omega) hrsp hk1 hrt1 hsl
    ((df_leaf hm).trans hdf) ho1 (by omega) hrdi hj hrsi hrdx hcn1
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc
    (fun m hm => hIH (S - 192) σ _ _ hS' m hm) hPc rfl (σ := σc) (res := []) (resM := resC o rj)
    (p := A.rs.length) (lim := lim) (clim := [(0, o, o + 24)]) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data (S - 192) a ∨ (st1.data.dmem.get? a).isNone) ok ?_)
    fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  rintro st2 ⟨σ', c, bs, hpost, -, hown, r0, r8, r16, hnode, hent, hperm, ⟨hhand, -, hl'⟩, hdf2, hhk⟩
  change UsizeAt st2.data.dmem (reg st1.data .rdi) c.addr.toNat at r0
  change UsizeAt st2.data.dmem (off (reg st1.data .rdi) 8) (h - 1) at r8
  change UsizeAt st2.data.dmem (off (reg st1.data .rdi) 16) (count (edgesOf n)[j]) at r16
  change RtPost rt (S - 192) σ σ' (InRange (reg st1.data .rdi) 24) st1.data st2.data at hpost
  rw [hrdi] at r0 r8 r16 hpost
  have hb0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 192, 200) :=
    hstd.frame'
  have hbase0 : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 192 := Env.base_eq hb0
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  have hown' : ∀ p, σ'.own p → σ.own p ∨ (st1.data.dmem.get? p).isNone := hown
  have hrtc : RtOk rt σ0 m0 σ' st2.data := ⟨hpost.rtAt, fun p hp =>
    (hown' p hp).elim (hrt1.2 p) (fun h => hk1.isNoneRt h), hrt1.hole.trans hhk,
    hpost.threads.1.trans hrt1.threads.1, hpost.threads.2.trans hrt1.threads.2⟩
  have hnew : ∀ b ∈ bs, NewBlk σ0 m0 σ' st2.data b.1 b.2 := fun b hb =>
    ⟨(hhand b hb).1, (hhand b hb).2.1, fun i hi => ⟨((hhand b hb).2.2 i hi).1.elim (hrt1.2 _)
      fun h => h.elim (fun h => hk1.isNoneRt h) False.elim, ((hhand b hb).2.2 i hi).2.1⟩⟩
  -- the frame's words the call wrote
  have hw0 : gC σc [] (resC o rj) (A.envAt k g st.data) st2.data rj = c.addr := by
    simp only [gC, resC, List.find?, beq_self_eq_true]
    show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 o) = _
    rw [hbase0, word_of_usizeAt r0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw8 : (gC σc [] (resC o rj) (A.envAt k g st.data) st2.data (rj + 1)).toNat = h - 1 := by
    simp only [gC, resC, List.find?, show (rj == rj + 1) = false by simp, beq_self_eq_true]
    show (word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8))).toNat = _
    rw [hbase0, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [word_of_usizeAt r8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r8.1]
  have hw16 : (gC σc [] (resC o rj) (A.envAt k g st.data) st2.data (rj + 2)).toNat =
      count (edgesOf n)[j] := by
    simp only [gC, resC, List.find?, show (rj == rj + 2) = false by simp,
      show (rj + 1 == rj + 2) = false by simp, beq_self_eq_true]
    show (word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 16))).toNat = _
    rw [hbase0, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [word_of_usizeAt r16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r16.1]
  -- the callee's frame: the result's 24 bytes are the cut's clobbered range
  have hG : ∀ a, InRange (rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 o) 24 a →
      InLim (A.envAt k g st.data) [(0, o, o + 24)] a := fun a ha => by
    refine ⟨_, List.mem_singleton_self _, _, _, hb0, ?_⟩
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]; omega),
      toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo] at ha
    dsimp only
    rw [hlo]
    omega
  refine ⟨⟨hpost.frame.mono fun a ha => ?_, fun a ha => ?_, fun r b sz hr i hi ha => ?_,
      hpost.keep.map_rt (f := fun R a =>
        (σ.own a ∨ scratch st1.data (S - 192) a ∨ (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a))
        (fun a h => ⟨.inl h, hrt1.2 a h⟩), hpost.regs⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq hB5), (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; exact hbdok _ q hq),
    fun a ha => ha.elim (fun ha => .inl (covered_all (ex := exOf [] (resC o rj)) (gC_gok _ _ _ _ _) cov ha))
      (fun ha => .inr (.inl ha)),
    hP' st2 σ' c bs hrtc hpost.keep (hpost.frame.mono fun a ha => ha.imp_right (Or.imp_right
      (Or.imp_left fun h => lim_not_built hpre hS hA hc (lim := [(0, o, o + 24)])
        (by simp [LimFR]; omega) (hG a h)))) hown' hnode hent hperm hnew hl' hw0 hw8 hw16 hdf2⟩
  · rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · exact .inl (hG a ha)
    · exact .inr (.inl (.inr (.inr ha)))
  · rcases ha with ha | ha | ha
    · exact (hrt1.2 a ha).elim (fun h => .inl (.inl h)) .inr
    · exact .inl (callee_out hC (by omega) hrsp ha).1
    · exact (hk1.isNoneRt ha).elim (fun h => .inl (.inl h)) .inr
  · have hmap := hk1' _ (hA.wf.mapped r b sz hr i hi)
    rcases Nat.lt_or_ge r 5 with h5 | h5
    · rcases ha with ha | ha | ha
      · exact reg0_not_own hC hstd hrt1 h5 hr hi ha
      · have ho := (callee_out hC (by omega) hrsp ha).2
        rcases hstd.cases h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
        · have := (frame_in hC hi).1
          omega
        · exact (hmine i hi).2.2.1 ho.2
      · rw [Option.isNone_iff_eq_none.mp ha] at hmap; cases hmap
    · obtain ⟨hb0', hno⟩ := (hblk r h5 b sz hr).2.2 i hi
      rcases ha with ha | ha | ha
      · exact hno ha
      · obtain ⟨hm', hn'⟩ := stack_ok hC (callee_out hC (by omega) hrsp ha).2.2
        rcases hb0' with h' | h'
        · exact hn' h'
        · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
      · rw [Option.isNone_iff_eq_none.mp ha] at hmap; cases hmap

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
