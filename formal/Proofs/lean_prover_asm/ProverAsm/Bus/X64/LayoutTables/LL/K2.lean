module

public import ProverAsm.Bus.X64.LayoutTables.LL.K1
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Contract
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live
public import ProverAsm.Bus.X64.LayoutTables.Limb.Off

/-!
# `layout_limb`: `a = b` set, the constant dropped

`dying_next`'s precondition at a call from the frame's base (`dn_pre`): the iterator at the frame's 40, the result's
handle at the frame's 160, the tree's live blocks, the GOT slot of `free`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt HeadAt count restBlocks kvAt
  DyingNextPre DyingNextPost DyingNextSpec dyingNextLabel)
open ProverAsm.Bus.X64.LayoutOf (SlotsOwn)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- **A frame range** from offset `o ≥ 8`, `n` bytes: off a callee's stack (entered at the frame's base), none the
runtime's, apart from the GOT slots. -/
theorem frame_range (h : LayoutLimbPre rt S σ0 e o miss m0) (hSd : Sd + 544 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d = frB 544 m0) {w n : Nat} (ho : 8 ≤ w) (hn : 0 < n)
    (hon : w + n ≤ 552) :
    OffStack d Sd (frB 544 m0 + BitVec.ofNat 64 w) n ∧
      (∀ i < n, ¬σ.own (off (frB 544 m0 + BitVec.ofNat 64 w) i)) ∧ GotApart (frB 544 m0 + BitVec.ofNat 64 w) n := by
  have hC := ctx h (by omega)
  unfold frB at hrsp ⊢
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hb : (rspOf m0 - BitVec.ofNat 64 544).toNat = (rspOf m0).toNat - 544 := rsp_sub (by omega)
  have hft := frame_toNat hC (F := 544) (j := w) (by omega)
  have hbyte : ∀ i < n, off (rspOf m0 - BitVec.ofNat 64 544 + BitVec.ofNat 64 w) i =
      rspOf m0 - BitVec.ofNat 64 544 + BitVec.ofNat 64 (w + i) :=
    fun i _ => by rw [off, addr_add]
  refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun i hi => ?_, fun l hl t ht hin => ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by rw [hb]; omega), hb, hft]
    omega
  · rw [hbyte i hi]
    exact frame_not_own hC hrt (frame_in hC (by omega)).1 (frame_in hC (by omega)).2
  · have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 544 + BitVec.ofNat 64 w) n := by unfold NoWrap; omega
    obtain ⟨i, hi, he⟩ := addr_of_range ((inRange_iff hnw).mp hin).1 ((inRange_iff hnw).mp hin).2
    rw [addr_add] at he
    exact frame_not_got hC (j := w + i) (by omega) hl ht he.symm

/-- **A known frame word after a leaf that leaves it alone.** -/
theorem kword_leaf (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {w : Nat} {v : Sym} (hw : (⟨0, w, 8, v⟩ : Write) ∈ c.words)
    (ho : w + 8 ≤ 552) (hun : untouched Sy 0 w 8 = true) :
    UsizeAt d1.dmem (frB 544 m0 + BitVec.ofNat 64 w) (v.eval (c.envAt k g st.data)).toNat := by
  have hb0 := (std_cut h (ctx h hS) hA hc h22).regsOk.frame' (k := k) (d := st.data)
  have hs := untouched_same hm hb0 ho hun
  refine usizeAt_of_bytes fun i hi => ?_
  rw [hs i hi]
  have := hA.m.known _ hw i hi
  rw [Env.base_eq hb0] at this
  rw [addr_add]
  exact this

/-- **The GOT slot of `free`** at a state whose runtime holds its slots: the loader's form, apart from a callee's
stack (entered at the frame's base) and from the frame's ranges `areas`. -/
theorem got_at (h : LayoutLimbPre rt S σ0 e o miss m0) (hSd : Sd + 544 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d = frB 544 m0) {areas : List (BitVec 64 × Nat)}
    (har : ∀ a ∈ areas, 0 < a.2 ∧ ∃ o, 8 ≤ o ∧ o + a.2 ≤ 552 ∧ a.1 = frB 544 m0 + BitVec.ofNat 64 o) :
    SlotsOwn σ Sd areas ["free"] d := by
  have hC := ctx h (by omega)
  unfold frB at hrsp har
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfree : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.1.2.2
  have hnwG := (hgs.1 _ hfree).2.1
  have hb : (rspOf m0 - BitVec.ofNat 64 544).toNat = (rspOf m0).toNat - 544 := rsp_sub (by omega)
  refine ⟨⟨fun l hl => ?_, by simp⟩, fun l hl i hi => ?_⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨fun i hi => ?_, hnwG, ?_, fun a ha => ?_⟩
    · rw [Int.toBytes_length] at hi
      rw [GotSlots.byte hgs hfree hi]
      have hv := Sym.toBytes_setWidth (Kraken.Labels.label! "free").toBitVec 8 i hi
      simp only [BitVec.setWidth_eq] at hv
      rw [List.getElem?_eq_getElem (by simpa only [Int.toBytes_length] using hi)] at hv
      exact (Option.some.inj hv).symm ▸ rfl
    · refine apart_of_pt (by decide) (by omega) fun i hi j hj he => hC.got _ hfree i hi ?_
      rw [he]
      have h2 : (rspOf d - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - 544 - Sd := by
        rw [hrsp, rsp_sub (by rw [hb]; omega), hb]
      have h3 : (rspOf d - BitVec.ofNat 64 Sd + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 544 - Sd + j := by
        rw [toNat_add_ofNat _ _ (by rw [h2]; omega), h2]
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, h3]
      omega
    · obtain ⟨hpos, o, ho, hon, he⟩ := har a ha
      rw [he]
      exact ProverAsm.Bus.X64.LayoutOf.DyingNext.apart_symm (apart_of_pt hpos (by decide) fun i hi j hj hh =>
        frame_not_got hC (j := o + i) (by omega) hfree hj (by rw [← addr_add]; exact hh))
  · simp only [List.mem_singleton] at hl
    subst hl
    exact (hgs.1 _ hfree).2.2 i hi

/-- A frame byte is data memory along the function. -/
theorem frame_mapped (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {d : MachineData}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {o n : Nat} (hon : o + n ≤ 552) :
        Mapped d.dmem (frB 544 m0 + BitVec.ofNat 64 o) n :=
  fun i hi => by
    have hC := ctx h hS
    rw [addr_add]
    have h' := frame_ok hC (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2
    exact hk.getRt h'.2.1 h'.1

/-- **`dying_next`'s precondition** at a call from the frame's base: RSI the iterator at the frame's 40 in the state
`fr`, RDI the frame's 160; the tree's live blocks new, live and pairwise apart. -/
theorem dn_pre (h : LayoutLimbPre rt S σ0 e o miss m0) (hSd : Sd + 544 ≤ S) {σ : RtState} {d : MachineData}
    (hrt : RtOk rt σ0 m0 σ d) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hdf : d.df = false)
        (hrsp : rspOf d = frB 544 m0)
    (hrsi : reg d .rsi = frB 544 m0 + BitVec.ofNat 64 40) (hrdi : reg d .rdi = frB 544 m0 + BitVec.ofNat 64 160)
    {fr : Front} (hit : IterAt d.dmem (frB 544 m0 + BitVec.ofNat 64 40) fr)
    (hbl : ∀ b ∈ fr.blocks, b ∈ σ.live ∧ NewBlk σ0 m0 σ d b.1 b.2 ∧ 0 < b.2)
    (hpw : fr.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    DyingNextPre rt Sd σ fr d := by
  have hS : 544 ≤ S := by omega
  have hC := ctx h hS
  have fi := frame_range h hSd hrt hrsp (w := 40) (n := 72) (by decide) (by decide) (by decide)
  have fo := frame_range h hSd hrt hrsp (w := 160) (n := 24) (by decide) (by decide) (by decide)
  obtain ⟨hS0, hS1⟩ := hC.stack
  unfold DyingNextPre
  rw [hrsi, hrdi]
  refine ⟨callee_rtPre_rt hC hSd hrsp hk hrt, frame_mapped h hS hk (by decide), frame_mapped h hS hk (by decide), hit,
    fun b hb => (hbl b hb).1, ⟨fun r hr => ?_, ?_⟩, got_at h hSd hrt hrsp fun a ha => ?_, hdf⟩
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact fi
    · exact fo
    · obtain ⟨hlive, hnb, hpos⟩ := hbl r hr
      exact ⟨⟨hnb.2.1, newBlk_apart_stack hC hSd hrsp hnb hpos⟩, fun i hi => (hnb.2.2 i hi).2,
        hrt.1.2.2.2.1 r hlive⟩
  · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) hpw)
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart
        dsimp only
        unfold frB
        rw [frame_toNat hC (by decide), frame_toNat hC (by decide)]
        omega
      · obtain ⟨-, hnb, hpos⟩ := hbl r hr
        exact ProverAsm.Bus.X64.LayoutOf.DyingNext.apart_symm
          (newBlk_apart_frame hC hnb hpos (o := 40) (l := 72) (by decide) (by decide))
    · obtain ⟨-, hnb, hpos⟩ := hbl r hr
      exact ProverAsm.Bus.X64.LayoutOf.DyingNext.apart_symm
        (newBlk_apart_frame hC hnb hpos (o := 160) (l := 24) (by decide) (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨by simp, 40, by decide, by simp, rfl⟩
    · exact ⟨by simp, 160, by decide, by simp, rfl⟩

omit [Host] in
/-- A range inside a larger one from the same base. -/
theorem inRange_shift {b p : BitVec 64} {j n : Nat} (h : InRange (b + BitVec.ofNat 64 j) n p)
    (hj : j + n < 2 ^ 64) : InRange b (j + n) p := by
  unfold InRange at h ⊢
  have e : p - b = (p - (b + BitVec.ofNat 64 j)) + BitVec.ofNat 64 j := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The constant's tree as the first `dying_next` finds it: the lazy root of the record's tree. -/
def frOf (s : GShape) : Front :=
  match s.forms with
  | [some n] => .root n 0
  | _ => .taken

omit [Host] in
theorem restBlocks_leaf (a : BitVec 64) (keys : List (Buf × List Nat × E)) (j : Nat) :
    restBlocks (.mk a keys []) j = [(a, 544)] := by
  rw [LayoutOf.DyingNext.restBlocks_mk]
  simp [Node.size]

omit [Host] in
/-- The step from the lazy root of a leaf with entries: its entry `0`, no node deallocated. -/
theorem step_leaf {a : BitVec 64} {keys : List (Buf × List Nat × E)} (hc : 0 < count (.mk a keys [])) :
    LayoutOf.DyingNext.Front.step (.root (.mk a keys []) 0) =
      (.edge (.mk a keys []) 0 1, some (a, 0, 0), []) := by
  have h1 : LayoutOf.DyingNext.Front.step (.root (.mk a keys []) 0) =
      (.edge (.mk a keys []) 0 1, some (kvAt (.mk a keys []) 0 0),
        LayoutOf.DyingNext.climbed (.mk a keys []) 0) := by
    simp [LayoutOf.DyingNext.Front.step, hc]
  have h2 : kvAt (.mk a keys []) 0 0 = (a, 0, 0) := by
    rw [LayoutOf.DyingNext.kvAt_mk]
    simp
  have h3 : LayoutOf.DyingNext.climbed (.mk a keys []) 0 = [] := by
    rw [LayoutOf.DyingNext.climbed_mk]
    simp
  rw [h1, h2, h3]

/-- After the first `dying_next`: the iterator at the edge after the constant's entry, the handle that entry's
(the leaf at `a`, its key `0`). -/
def X1 (m0 : MachineData) (a : BitVec 64) (d : MachineData) : Prop :=
  ∃ keys : List (Buf × List Nat × E), keys.length = 1 ∧
    IterAt d.dmem (frB 544 m0 + BitVec.ofNat 64 40) (.edge (.mk a keys []) 0 1) ∧
    HandleAt d.dmem (frB 544 m0 + BitVec.ofNat 64 160) (some (a, 0, 0))

omit [Host] in
theorem gC_dn [Kraken.Labels] {env : Env} {d2 : MachineData} {j : Nat} (hj : j < 60) :
    gC [] [] dnRes env d2 j = env.vars j := by
  have h1 : (dnRes.find? fun q => q.2.2 == j) = none := by
    simp only [dnRes, List.find?]
    have : (60 == j) = false := by simp; omega
    have : (61 == j) = false := by simp; omega
    have : (62 == j) = false := by simp; omega
    simp [*]
  simp only [gC, List.find?, h1]
  rfl

/-- **The first `dying_next`**, from `kD1` to `kE1`: the constant's tree the record's, at its lazy root. -/
theorem kd1_step (hp : Placed code k) (hdn : DyingNextSpec rt Sd) (hSd : Sd + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kD1 (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8), (g 53, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 kE1
      (fun g' d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g' 52, 8), (g' 53, 544)] g' d ∧ X1 m0 (g' 51) d) g' st')
      st := by
  have hS : 544 ≤ S := by omega
  have h22 := hA.p.2.1.1
  have hC := ctx h hS
  have hstd := (std_cut h hC hA (by decide) h22).regsOk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKD1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2⟩ := kd1_regs
  have hF1 := l_keepQ h hS (c := kD1) (by decide) hA h22 hA.p (W := []) (fun _ h => nomatch h)
    (fun _ h => nomatch h) hm (callOk2_within kd1_call) (by decide +kernel)
    (fun q hq h7 => absurd h7 (by simp at hq; subst hq; decide)) (by simp) (by simp [k_kept.2.2.2.2.2.1])
  have hx := frame8_leaf h hS (c := kD1) (by decide) (by decide) rfl hA h22 hm k_kept.2.2.2.2.2.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsi : reg st1.data .rsi = frB 544 m0 + BitVec.ofNat 64 40 := (hm.regs .rsi _ hr2).trans (hstd.ptr 40)
  have hrdi : reg st1.data .rdi = frB 544 m0 + BitVec.ofNat 64 160 := (hm.regs .rdi _ hr1).trans (hstd.ptr 160)
  have hv7 : (Sym.ptr 7 0).eval (kD1.envAt k g st.data) = g 51 := by
    show (kD1.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (b := g 51) (n := 544) (by show (kD1.regions g)[7]? = _; rw [Cut.regions_get]; rfl)]
    exact BitVec.add_zero _
  -- the iterator's words
  have i40 := kword_leaf h hS (c := kD1) (by decide) hA h22 hm (w := 40) (v := .lit 1) (by decide) (by decide)
    kd1_un.1
  have i48 := kword_leaf h hS (c := kD1) (by decide) hA h22 hm (w := 48) (v := .lit 0) (by decide) (by decide)
    kd1_un.2.1
  have i56 := kword_leaf h hS (c := kD1) (by decide) hA h22 hm (w := 56) (v := .ptr 7 0) (by decide) (by decide)
    kd1_un.2.2.1
  have i64 := kword_leaf h hS (c := kD1) (by decide) hA h22 hm (w := 64) (v := .lit 0) (by decide) (by decide)
    kd1_un.2.2.2.1
  have i104 := kword_leaf h hS (c := kD1) (by decide) hA h22 hm (w := 104) (v := .lit 1) (by decide) (by decide)
    kd1_un.2.2.2.2
  rw [hv7] at i56
  simp only [Sym.eval, BitVec.toNat_ofNat] at i40 i48 i64 i104
  have hoff : ∀ j, off (frB 544 m0 + BitVec.ofNat 64 40) j = frB 544 m0 + BitVec.ofNat 64 (40 + j) := fun j => by
    rw [off, addr_add]
  refine Eventually.mono (Limb.held_callXD (l := dyingNextLabel)
    (Pc := fun σ s => DyingNextPre rt Sd σ (frOf s)) (Qc := fun σ s => DyingNextPost rt Sd σ (frOf s))
    (fun σ s m hm' => Eventually.mono (hdn σ (frOf s) m hm') fun _ hx => .inl hx) hC (d := 0) (Sr := Sd)
    (by decide) (by omega) (B := kE1) (p := 10) (by decide) rfl (r := rK) (rk := rK) (r' := rK) hA hstd hm hpc hF1
    (σs := []) (res := []) (resM := dnRes) (ws := [(40, 32), (104, 8), (160, 24)]) (by decide)
    (lim := [(0, 0, 544)]) kd1_call (by decide +kernel) hr0 (by decide) (recsIn_rL (by simp)) (by simp)
    (fun d2 q hq => by simp [kE1, withRes, mk] at hq)
    (padF := fun g => [(g 52, 8), (g 53, 544)]) (hpad := fun d2 => by
      simp only [gC_dn (show 52 < 60 by decide), gC_dn (show 53 < 60 by decide)]; rfl) ?_ ?_
    (Q := fun g' => PL m0 (P51 P) g' ∧ g' 51 = g 51) (fun d2 => by
      obtain ⟨h22', hPg, h51⟩ := hF1.2.1
      have hk := keep_gC (k := k) (σs := []) (res := []) (resM := dnRes) (c := kD1) (d := st1.data) (d2 := d2) (by simp)
        (by simp) (by simp [dnRes]) hP ⟨h22', hPg⟩
      exact ⟨⟨hk.1, hk.2, by rw [gC_dn (by decide)]; exact h51⟩, by rw [gC_dn (by decide)]; rfl⟩)
    (X := X1 m0 (g 51)) ?_)
    fun st2 hx => ?_
  · -- `dying_next`'s precondition
    intro σ s hrt hperm hnb hat hrsp1 hk hdf
    obtain ⟨keys, ht, hl1, hn, he⟩ := rec_tree hat hx
    have hfr : frOf s = .root (.mk (g 51) keys []) 0 := by simp [frOf, ht]
    rw [hfr]
    have hblk : (g 51, 544) ∈ s.blocks rK := rec_blocks hat hx
    have hmem : (g 51, 544) ∈ [(g 52, 8), (g 53, 544)] ++ s.blocks rK := List.mem_append_right _ hblk
    have hbs : Front.blocks (.root (.mk (g 51) keys []) 0) = [(g 51, 544)] := restBlocks_leaf _ _ _
    refine dn_pre h hSd hrt hk hdf (by rw [hrsp1]; exact BitVec.add_zero _) hrsi hrdi ?_ (fun b hb => ?_)
      (by rw [hbs]; exact List.pairwise_singleton _ _)
    · have hcount : count (.mk (g 51) keys []) = 1 := by
        show (Node.entries _).length = 1
        rw [he]
        rfl
      unfold NodeAt at hn
      obtain ⟨hl11, h538, h0, -, -, -⟩ := hn
      refine ⟨i40, by rw [hoff]; exact i48, by rw [hoff]; exact i56, by rw [hoff]; exact i64,
        by rw [hoff, hcount]; exact i104, ?_⟩
      rw [LayoutOf.DyingNext.frontAt_mk]
      exact ⟨⟨hl11, h538, h0⟩, fun _ => ⟨rfl, Nat.zero_le _⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    · rw [hbs, List.mem_singleton] at hb
      subst hb
      exact ⟨hperm.mem_iff.mpr (List.mem_append_left _ hmem), hnb _ hmem, by simp⟩
  · -- the call's footprint
    intro s hat
    refine ⟨s, [], [], hat, by simp, ?_, fun σ d2 hq => ?_⟩
    · simpa using blkQ (c := kD1) (bl := [(52, 8), (53, 544)]) rfl (by decide) (by decide) hat hx
        (pad := [(g 52, 8), (g 53, 544)]) (by simp)
    obtain ⟨keys, ht, hl1, -, he⟩ := rec_tree hat hx
    have hfr : frOf s = .root (.mk (g 51) keys []) 0 := by simp [frOf, ht]
    have hstep : (frOf s).step = (.edge (.mk (g 51) keys []) 0 1, some (g 51, 0, 0), []) := by
      rw [hfr]
      have hcount : 0 < count (.mk (g 51) keys []) := by
        show 0 < (Node.entries _).length
        rw [he]
        decide
      exact step_leaf hcount
    obtain ⟨σ', hpost, hno, hlive, -, -, hdf2, hhk⟩ := hq
    rw [hstep] at hpost hlive
    refine ⟨σ', [], _, hpost, fun a ha => ?_, fun a ha _ => hno a ?_, ⟨[], [], [],
      ⟨σ.live, .refl _, by rw [hlive]; rfl⟩, .refl _, .refl _⟩, ⟨fun b hb => by simp at hb, hdf2, hhk,
      fun _ hat' => ⟨s, hat', by simp⟩⟩⟩
    · rw [hrsi, hrdi] at ha
      rcases ha with ha | ha | ha | ⟨b, hb, -⟩
      · exact .inl ⟨(40, 32), by simp, ha⟩
      · rw [hoff] at ha
        exact .inl ⟨(104, 8), by simp, ha⟩
      · exact .inl ⟨(160, 24), by simp, ha⟩
      · simp at hb
    · rw [hrsi, hrdi] at ha ⊢
      rcases ha with ha | ha | ha | ⟨b, hb, -⟩
      · exact .inl (by unfold InRange at ha ⊢; omega)
      · exact .inl (inRange_shift (j := 64) (n := 8) ha (by decide))
      · exact .inr ha
      · simp at hb
  · -- after the call
    intro σ s sk d2 hat _ hq _
    obtain ⟨keys, ht, hl1, -, he⟩ := rec_tree hat hx
    have hfr : frOf s = .root (.mk (g 51) keys []) 0 := by simp [frOf, ht]
    have hstep : (frOf s).step = (.edge (.mk (g 51) keys []) 0 1, some (g 51, 0, 0), []) := by
      rw [hfr]
      have hcount : 0 < count (.mk (g 51) keys []) := by
        show 0 < (Node.entries _).length
        rw [he]
        decide
      exact step_leaf hcount
    obtain ⟨σ', -, -, -, hit, hh, -⟩ := hq
    rw [hstep, hrsi] at hit
    rw [hstep, hrdi] at hh
    exact ⟨keys, hl1, hit, hh⟩
  · rcases hx with hx | ⟨g', hA'⟩
    · exact .inl hx
    · obtain ⟨⟨hdf, ⟨hPL, h51⟩, rest⟩, hX⟩ := hA'.p
      refine .inr ⟨g', hA'.withP ⟨⟨hdf, hPL, rest⟩, ?_⟩⟩
      rw [h51]
      exact hX

/-- **`held_edge` to a cut with aliases**, each holding at the next state (`hal`). -/
theorem held_edgeA {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 A P0 g st) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ st.data x.1 x.2) (hbl : BlkIn 7 A g L)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true) (hcv : (A.dirty ++ lim).all (coveredP σs [] A B 7) = true)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σs (A.envAt k g st.data)) st'.data) :
    AtLL k S σ0 m0 B P' (gOf σs (A.envAt k g st.data)) st' := by
  refine hA.next hm hpc hok (fresh2_none hBl) hal hbd (fun a h => ?_) hP
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · have hcq := List.all_eq_true.mp hcv q hq
    simp only [coveredP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcq
    rcases hcq with ⟨hpq, hsz⟩ | hcq
    · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
      have hsz' : sz = (A.rs.getD q.1 (0, 0)).2 := by
        rw [Cut.regions_get] at hb'
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
        cases hxe
        simp [List.getD_eq_getElem?_getD, hx]
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      obtain ⟨x, hx, hxa⟩ := (hbl q.1 (.inl hpq.1) b sz hb').2 i hi
      have hnw := (hnb x hx).2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hxa
      obtain ⟨i', hi', he⟩ := addr_of_range hxa.1 hxa.2
      exact .inr (he ▸ ((hnb x hx).2.2 i' hi').1)
    · exact .inl (covered_spec (fun _ _ => rfl) hcq ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · exact .inr h

/-- **A frame word a cut knows** at its state. -/
theorem kword (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {w : Nat} {v : Sym}
    (hw : (⟨0, w, 8, v⟩ : Write) ∈ c.words) :
    UsizeAt st.data.dmem (frB 544 m0 + BitVec.ofNat 64 w) (v.eval (c.envAt k g st.data)).toNat := by
  have hb0 := (std_cut h (ctx h hS) hA hc h22).regsOk.frame' (k := k) (d := st.data)
  refine usizeAt_of_bytes fun i hi => ?_
  have := hA.m.known _ hw i hi
  rw [Env.base_eq hb0] at this
  rw [addr_add]
  exact this

omit [Host] in
theorem X1_dmem {a : BitVec 64} {d d' : MachineData} (h : X1 m0 a d) (hd : d'.dmem = d.dmem) : X1 m0 a d' := by
  unfold X1 at h ⊢
  rw [hd]
  exact h

omit [Host] in
theorem bv_of_toNat {x y : BitVec 64} {n : Nat} (hx : x.toNat = n) (hy : y.toNat = n) : x = y :=
  BitVec.eq_of_toNat_eq (hx.trans hy.symm)

/-- **After the first `dying_next`**: the handle the constant's entry, nonzero, to `kF1` (the leaf at the handle's
key's address). -/
theorem ke1_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kE1 (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8), (g 53, 544)] g d ∧
      X1 m0 (g 51) d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 kF1 (fun g d =>
      Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8), (g 53, 544)] g d ∧ X1 m0 (g 51) d) g' st') st := by
  obtain ⟨hF, hX⟩ := hA.p
  have h22 := hF.2.1.1
  have h51 := hF.2.1.2.2
  obtain ⟨keys, hl1, hit, hh0, hh8, hh16⟩ := id hX
  have k160 := kword h hS (c := kE1) (by decide) hA h22 (w := 160) (v := .var 60) (by decide)
  have k176 := kword h hS (c := kE1) (by decide) hA h22 (w := 176) (v := .var 62) (by decide)
  have h60 : g 60 = g 51 := bv_of_toNat (Tables.UsizeAt.unique k160 hh0) rfl
  have h62 : g 62 = 0 := bv_of_toNat (Tables.UsizeAt.unique k176 (by simpa [off, addr_add] using hh16)) rfl
  have hx := frame8 h hS (c := kE1) (by decide) (by decide) rfl hA h22
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKE1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => .done _ ⟨gOf [] (kE1.envAt k g st.data), ?_⟩, trivial⟩
  · exfalso
    have := (zero_test (.var 60) hc.1).mp rfl
    exact h51 (h60 ▸ this)
  · have hdm := nowrite_dmem hA hm ke1_within
    obtain ⟨-, -, -, σ, s, -, -, hnb, hat⟩ := hF
    refine held_edgeA (B := kF1) (p := 10) (by decide) hA hnb
      (blkQ (c := kE1) (bl := [(52, 8), (53, 544)]) rfl (by decide) (by decide) hat hx (by simp)) hm hpc ke1_edge
      (by decide +kernel) (fun q hq => ?_) (fun q hq => by simp [kF1, withRes, mk] at hq)
      ⟨held_dmem hA.p.1 hdm hm.df, X1_dmem hX hdm⟩
    simp only [kF1, withRes, mk, List.mem_singleton] at hq
    subst hq
    have hb7 : (kF1.envAt k (gOf [] (kE1.envAt k g st.data)) st'.data).regions[7]? = some (g 51, 544) := by
      show (kF1.regions _)[7]? = _
      rw [Cut.regions_get]
      rfl
    rw [Env.base_eq hb7]
    show BinOp.apply .add .W64 (g 60) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 62)
      (BinOp.apply .mul .W64 (g 62) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g 51 + BitVec.ofInt 64 0
    rw [h60, h62]
    simp [BinOp.apply, low, ext, Width.bits]

/-- `col(x, 0)`'s leaf at `l`, its key's buffer at `kb`. -/
abbrev colN (l kb : BitVec 64) (x : Nat) : Node := .mk l [(⟨1, kb⟩, [x], eNew 1 0 0)] []

/-- After the first `dying_next`, the constant's leaf no longer a region: `X1`, the constant's root word, its key's
capacity word `0`, `col(x, 0)` in the result (its leaf at `l`, its key's buffer at `kb`), of height `0`. -/
def X2 (m0 : MachineData) (a l kb : BitVec 64) (x : Nat) (d : MachineData) : Prop :=
  X1 m0 a d ∧ UsizeAt d.dmem (frB 544 m0 + BitVec.ofNat 64 8) a.toNat ∧ UsizeAt d.dmem (a + BitVec.ofNat 64 8) 0 ∧
    FormAt d.dmem (reg m0 .rdi) (.term [x] (eNew 1 0 0)) (some (colN l kb x)) ∧ HeightsAt d.dmem (reg m0 .rdi) 1 0

/-- **To the second `dying_next`**, from `kF1` (the key's capacity `0`, no `free`) to `kD2`: the constant's leaf
and `col(a, 0)`'s blocks no longer regions, their words in `X2`. -/
theorem kf1_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kF1 (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8), (g 53, 544)] g d ∧
      X1 m0 (g 51) d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 kD2 (fun g d =>
      Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8), (g 53, 544)] g d ∧
        X2 m0 (g 51) (g 53) (g 52) (g 25).toNat d) g' st') st := by
  obtain ⟨hF, hX⟩ := hA.p
  have h22 := hF.2.1.1
  have hx := frame8 h hS (c := kF1) (by decide) (by decide) rfl hA h22
  have hb1 := res_region (c := kF1) (by decide) hA (d := st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKF1 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨gOf [] (kF1.envAt k g st.data), ?_⟩, trivial⟩
  have hdm := nowrite_dmem hA hm kf1_within
  have hb7 : (kF1.envAt k g st.data).regions[7]? = some (g 51, 544) := by
    show (kF1.regions g)[7]? = _
    rw [Cut.regions_get]
    rfl
  have hb8 : (kF1.envAt k g st.data).regions[8]? = some (g 52, 8 * 1) := by
    show (kF1.regions g)[8]? = _
    rw [Cut.regions_get]
    rfl
  have hb9 : (kF1.envAt k g st.data).regions[9]? = some (g 53, 544) := by
    show (kF1.regions g)[9]? = _
    rw [Cut.regions_get]
    rfl
  obtain ⟨-, -, hpad, σ, s, -, -, hnb, hat⟩ := hF
  have hbk0 : g 52 ≠ 0 := (hpad (g 52, 8) (by simp)).1
  have hbk8 : (g 52).toNat % 8 = 0 := (hpad (g 52, 8) (by simp)).2
  have hcol := Tables.inline_formK hA hm hb1 (o := 0) (by decide) hb8 hb9 (by decide) hbk0 hbk8
    (ks := [.var 25]) rfl kf1_col.1 kf1_col.2.1
  have hcap := Tables.usize_has (w := ⟨7, 8, 8, .lit 0⟩) hA hm kf1_col.2.2 hb7 (by decide)
  have h8 := Tables.usize_has (w := ⟨1, 8, 8, .lit 0⟩) hA hm
    (List.all_eq_true.mp kf1_col.1 _ (by simp [Tables.formWr])) hb1 (by decide)
  refine held_edge (B := kD2) (p := 7) (by decide) rfl hA hnb
    (blkQ (c := kF1) (bl := [(52, 8), (53, 544)]) rfl (by decide) (by decide) hat hx (by simp)) hm hpc kf1_edge
    (by decide +kernel) (fun q hq => by simp [kD2, withRes, mk] at hq)
    ⟨held_dmem hA.p.1 hdm hm.df, X1_dmem hX hdm, ?_, ?_, ?_, ?_⟩
  · rw [hdm]
    exact hx
  · have h' : UsizeAt st'.data.dmem (g 51 + BitVec.ofNat 64 8) 0 := by simpa [Sym.eval] using hcap
    exact h'
  · have h' : FormAt st'.data.dmem (reg m0 .rdi) (.term [(g 25).toNat] (eNew 1 0 0)) (some (colN (g 53) (g 52)
        (g 25).toNat)) := by simpa [Sym.eval, BitVec.add_zero] using hcol
    exact h'
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨0, by simpa [Sym.eval, off] using h8, le_refl _⟩

/-- **A leaf that writes only the frame** keeps every byte off the entry's stack. -/
theorem frame_leaf_keep (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hw : writesWithin Sy [(0, 0, 544)] = true) {p : BitVec 64}
    (hp : ¬scratchRet m0 S p) : d1.dmem.get? p = st.data.dmem.get? p := by
  have hC := ctx h hS
  have hb0 := (std_cut h hC hA hc h22).regsOk.frame' (k := k) (d := st.data)
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfb : (rspOf m0 - BitVec.ofNat 64 544).toNat = (rspOf m0).toNat - 544 := rsp_sub (by omega)
  refine hm.sameOutside_within hA.wf hw p fun ⟨q, hq, b, sz, hb, h1, h2⟩ => hp ?_
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [hfb] at h1 h2
  exact frame_stack hC (by omega) (by omega)

/-- After the second `dying_next`: no handle (a null node at the frame's 160), `col(x, 0)` in the result, of
height `0`. -/
def X3 (m0 : MachineData) (l kb : BitVec 64) (x : Nat) (d : MachineData) : Prop :=
  UsizeAt d.dmem (frB 544 m0 + BitVec.ofNat 64 160) 0 ∧
    FormAt d.dmem (reg m0 .rdi) (.term [x] (eNew 1 0 0)) (some (colN l kb x)) ∧ HeightsAt d.dmem (reg m0 .rdi) 1 0

/-- The constant's tree as the second `dying_next` finds it: the edge after its entry. -/
def frE (s : GShape) : Front :=
  match s.forms with
  | [some n] => .edge n 0 1
  | _ => .taken

omit [Host] in
theorem pathBlocks_leaf (a : BitVec 64) (keys : List (Buf × List Nat × E)) (j : Nat) :
    LayoutOf.DyingNext.pathBlocks (.mk a keys []) j = [(a, 544)] := by
  rw [LayoutOf.DyingNext.pathBlocks_eq, LayoutOf.DyingNext.path_mk]
  simp [Node.size, LayoutOf.DyingNext.Step.blk]

omit [Host] in
theorem frontEdge_leaf (a : BitVec 64) (keys : List (Buf × List Nat × E)) (j : Nat) :
    LayoutOf.DyingNext.frontEdge (.mk a keys []) j = (a, j) := by
  rw [LayoutOf.DyingNext.frontEdge_mk]
  simp

omit [Host] in
theorem count_leaf (a : BitVec 64) (keys : List (Buf × List Nat × E)) :
    count (.mk a keys []) = keys.length := by
  simp [count, Node.entries, Node.weave]

/-- A frame word a leaf leaves alone. -/
theorem fword_leaf (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 c P0 g st) (h22 : MissG m0 g) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {w v : Nat} (hw : w + 8 ≤ 552) (hun : untouched Sy 0 w 8 = true)
    (hv : UsizeAt st.data.dmem (frB 544 m0 + BitVec.ofNat 64 w) v) :
    UsizeAt d1.dmem (frB 544 m0 + BitVec.ofNat 64 w) v := by
  have hb0 := (std_cut h (ctx h hS) hA hc h22).regsOk.frame' (k := k) (d := st.data)
  exact UsizeAt.move hv (untouched_same hm hb0 hw hun)

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
