module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Keys
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the search's start

With the key's clone made (`kc3`, `k0`), `self`'s root: a tree's starts the search at its root
(`to_sn`); an empty `self` asks `malloc(544)` for one (`to_er`). The steps `kc3_step` (after the key's
`memcpy`; a key of length `2^64 - 1`, which no `Vec` has, never reaches `v`) and `k0_step` (an empty key,
the clone the dangling `8`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)

set_option Elab.async false

@[expose] public section

/-- The ghosts at the root: the node (30) and the height (31), `self`'s words `0` and `8`. -/
def σroot (σ28 : List (Nat × Sym)) : List (Nat × Sym) := (30, .load 5 0 8) :: (31, .load 5 8 8) :: σ28

/-- `self`'s root word nonzero. -/
def cRoot : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 5 0 8) (.load 5 0 8)) (.lit 0)

sym_walk wKc3 := run code jt cuts kc3.i kc3.S
sym_walk wK0 := run code jt cuts k0.i k0.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st st' : MachineState}

/-- A block of the world's tree is live, so at a nonzero address. -/
theorem world_addr {σ : RtState} {fc : FormRs} {T : Node} {xs : List (BitVec 64 × Nat)} {d : MachineData}
    (hW : World rt σ0 m0 tf σ fc (some T) xs d) : T.addr ≠ 0 := by
  obtain ⟨⟨⟨-, ⟨-, -, hmap⟩, -⟩, -⟩, -, -, -, ⟨r, -, hl⟩, -⟩ := hW
  obtain ⟨a, ks, es⟩ := T
  have hb : (a, Node.size es) ∈ σ.live :=
    hl.symm.mem_iff.mp (List.mem_append_left _ (List.mem_append_left _ node_blocks.1))
  exact (hmap _ hb).2.2.1

/-- **The search's start** at a tree's root, from a cut of the clone whose leaf writes nothing and finds
`self`'s root word nonzero. -/
theorem to_sn (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    (hP : PCl rt σ0 m0 f g tf tg g' st.data) {σ28 : List (Nat × Sym)}
    (h28 : ∀ q ∈ σ28, q.1 = 28) (hv28 : gOf (σroot σ28) (A.envAt k g' st.data) 28 = g' 28)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (sn 544).i))
    (hw : writesWithin Sy [] = true) (hok : edgeOk2 (σroot σ28) A (sn 544) 6 Sy [] = true)
    (hcov : (A.dirty ++ []).all (covered (σroot σ28) [] A (sn 544)) = true)
    (hcd : cRoot.eval (A.envAt k g' st.data) = false) :
    At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sn 544) (PSn rt σ0 m0 f g tf tg)
      (gOf (σroot σ28) (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  have hmem := mem_same hm hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  obtain ⟨t, h, kk, kb, m, c, σ, n, xs, hG, hW, hCl, hSp⟩ := hP
  set env := A.envAt k g' st.data
  have hb5 : env.base 5 = reg m0 .rdi := Env.base_eq (self_region hA hc)
  have hg : ∀ j, j ≠ 30 → j ≠ 31 → j ≠ 28 → gOf (σroot σ28) env j = g' j := fun j h1 h2 h3 => by
    have hne : ∀ q ∈ σroot σ28, q.1 ≠ j := by
      intro q hq
      simp only [σroot, List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact fun e => h1 e.symm
      · exact fun e => h2 e.symm
      · rw [h28 q hq]; exact fun e => h3 e.symm
    rw [gOf_keep hne]; rfl
  have hg' : ∀ j, j ≠ 30 → j ≠ 31 → gOf (σroot σ28) env j = g' j := fun j h1 h2 => by
    by_cases h3 : j = 28
    · subst h3; exact hv28
    · exact hg j h1 h2 h3
  -- the root word nonzero: a tree
  obtain ⟨-, -, hfa, -⟩ := id hW
  cases n with
  | none =>
    exfalso
    obtain ⟨u0, -⟩ := hfa
    have hz : env.load 5 0 8 = BitVec.ofNat 64 0 := load_usize (by rw [hb5, BitVec.add_zero]; exact u0)
    exact absurd ((zero_test (.load 5 0 8) hcd).mpr hz) (by decide)
  | some T =>
    obtain ⟨H, u0, u8, -, hn, hTe⟩ := hfa
    have e30 : gOf (σroot σ28) env 30 = T.addr := by
      show env.load 5 0 8 = _
      rw [load_usize (by rw [hb5, BitVec.add_zero]; exact u0), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e31 : (gOf (σroot σ28) env 31).toNat = H := by
      show (env.load 5 8 8).toNat = _
      rw [load_usize (by rw [hb5]; exact u8), BitVec.toNat_ofNat, Nat.mod_eq_of_lt u8.1]
    have hW' := world_frame hW hk (R := fun _ => False) (fun a _ => by rw [hmem]; rfl)
      (fun p _ hn => by rw [hmem]; exact hn) (fun _ h => h.elim)
      (fun _ _ _ _ h => h) (by rw [df_leaf hm]; exact hW.2.1)
    have hblk : (T.addr, Node.size T.edges) ∈ formBlocks (some T) := by
      obtain ⟨a, ks, es⟩ := T; exact node_blocks.1
    refine next_as hA hm hpc hok hcov ?_ (fun q hq => by cases hq) (fun q hq => by cases hq) ?_
    · refine fresh_world hpre hS (hA.kept.trans hk) hW' (by decide +kernel)
        (by rw [hg' 17 (by decide) (by decide)]; exact base17 hA)
        (by rw [hg' 5 (by decide) (by decide)]; exact (base0 hA hc).2.1)
        (fun r hr hro => by have := nro_of_check (ok := [0, 5]) (by decide +kernel) r hr hro; simpa using this)
        fun r hr b sz hb' => ?_
      have hr6 : r = 6 := by have := regions_lt (B := (sn 544).toCut) hb'; have : (sn 544).rs.length = 7 := rfl; omega
      subst hr6
      rw [show ((sn 544).regions _)[6]? = some (gOf (σroot σ28) env 30, 544) from rfl, e30,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide +kernel, by decide +kernel, by decide, _, List.mem_append_left _ hblk, 0,
        size_ge _, by simp⟩
    · refine ⟨t, h, kk, kb, m, c, T, H, [], T, σ, xs, ?_, hW', ?_, fun x hx => (hSp x hx).kept hk, ?_,
        around_root T m, by simp; omega, trivial, ?_, e30⟩
      · obtain ⟨hO, hkk, hgk, hus, hlim, hfr, h22⟩ := hG
        refine ⟨hO, hkk, hgk, hus, ?_, ?_, ?_⟩
        · rw [hg' 25 (by decide) (by decide), hg' 26 (by decide) (by decide), hg' 27 (by decide) (by decide)]
          exact hlim
        · rw [hg' 23 (by decide) (by decide), hg' 24 (by decide) (by decide)]; exact hfr
        · rw [hg' 22 (by decide) (by decide)]; exact h22
      · obtain ⟨h29, hcw, hxs, h8, ha⟩ := hCl
        unfold Clone
        rw [hg' 28 (by decide) (by decide), hg' 29 (by decide) (by decide), hmem]
        exact ⟨h29, hcw, hxs, h8, ha⟩
      · rw [hmem]; exact u8
      · rw [hmem, e31]; exact hn

/-- **`malloc(544)` for an empty `self`'s root**, from a cut of the clone whose leaf writes only the
return address and finds `self`'s root word zero: `er`, the result null or a new block. -/
theorem to_er {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S) (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    (hA6 : A.rs.length = 6)
    (hP : PCl rt σ0 m0 f g tf tg g' st.data) {σ28 : List (Nat × Sym)}
    (h28 : ∀ q ∈ σ28, q.1 = 28) (hv28 : gOf σ28 (A.envAt k g' st.data) 28 = g' 28)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    (hpc : Stop.Ok (A.envAt k g' st.data) k st' (.call "malloc" er.i))
    (hw : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    (hrdiS : Sy.reg .rdi = some (.lit 544))
    (hok : callOk2 σ28 [(.rax, 39)] [] A er 6 Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered σ28 (exOf [(.rax, 39)] []) A er) = true)
    (hcd : cRoot.eval (A.envAt k g' st.data) = true) {p : Pos} (hr : rank .er < rank p) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) er (PEr rt σ0 m0 f g tf tg false) g'' st2 (rtRel σ0.own) ∧
        μ .er g'' < μ p g') st' := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨t, h, kk, kb, m, c, σ, n, xs, hG, hW, hCl, hSp⟩ := hP
  set env := A.envAt k g' st.data
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 8)]) hw (by decide) hW
  have hSp1 : Spare σ0 m0 σ xs st'.data := fun x hx => (hSp x hx).kept hk1
  have hb5 : env.base 5 = reg m0 .rdi := Env.base_eq (self_region hA hc)
  -- the root word zero: no tree
  have hn : n = none := by
    cases n with
    | none => rfl
    | some T =>
      exfalso
      obtain ⟨-, -, ⟨-, u0, -⟩, -⟩ := id hW
      have hz : (Sym.load 5 0 8).eval env = 0 := (zero_test (.load 5 0 8) hcd).mp rfl
      have : env.load 5 0 8 = BitVec.ofNat 64 T.addr.toNat := load_usize (by rw [hb5, BitVec.add_zero]; exact u0)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact world_addr hW (this.symm.trans hz)
  subst hn
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 368 := rsp_leaf hA hc hm hrspS
  have hrdi : reg st'.data .rdi = BitVec.ofNat 64 544 := hm.regs .rdi _ hrdiS
  have hPc := callee_rtPre_rt hC hSr hrsp hk01 hW1.1
  have h22 : ∀ st2 : MachineState, gC σ28 [(.rax, 39)] [] (A.envAt k g' st.data) st2.data 22 = g' 22 := fun st2 => by
    rw [gC_gok σ28 [(.rax, 39)] [] _ st2.data 22 (by simp [exOf]),
      sv_of_not_mem σ28 fun q hq e => absurd (e.symm.trans (h28 q hq)) (by decide)]
    rfl
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; decide, hW1.2.1⟩ rfl (σ := σ28)
      (res := [(.rax, 39)])
    (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := []) (H' := Hp σ0 m0)
    (P' := PEr rt σ0 m0 f g tf tg false)
    (Rc := fun a => σ.own a ∨ scratch st'.data Sr a ∨ False ∨ (st'.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h, mu_rank (h22 st2) trivial hr⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  have hpost := hal.1
  have hk12 : KeptRel (rtRel σ.own) st'.data.dmem st2.data.dmem := hpost.keep
  set g'' := gC σ28 [(.rax, 39)] [] env st2.data
  have g39 : g'' 39 = reg st2.data .rax := rfl
  have hg : ∀ j, j ≠ 39 → j ≠ 28 → g'' j = g' j := fun j h1 h2 => by
    have e := gC_gok σ28 [(.rax, 39)] [] env st2.data j (by simp [exOf]; omega)
    rw [show g'' j = gC σ28 [(.rax, 39)] [] env st2.data j from rfl, e,
      sv_of_not_mem σ28 fun q hq e => h2 (e.symm.trans (h28 q hq))]; rfl
  have hg' : ∀ j, j ≠ 39 → g'' j = g' j := fun j h1 => by
    by_cases h2 : j = 28
    · subst h2; exact hv28
    · exact hg j h1 h2
  refine ⟨CallEff.of_rt hpost hk01 hW1.1.2 (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
      (call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun _ => False) (fun a h => h.elim) fun r h6 b sz hr => by
        have := regions_lt (B := A.toCut) (g' := g') hr
        omega),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 39)] []) (gC_gok _ _ _ _ _) hcov h))
      (fun h => .inr (.inl h)), ?_⟩
  -- the ghosts the entry's key keeps
  have hG' : Got m0 g tg t h kk kb m c g'' := by
    obtain ⟨hO, hkk, hgk, hus, hlim, hfr, h22⟩ := hG
    refine ⟨hO, hkk, hgk, hus, ?_, ?_, ?_⟩
    · rw [hg' 25 (by decide), hg' 26 (by decide), hg' 27 (by decide)]; exact hlim
    · rw [hg' 23 (by decide), hg' 24 (by decide)]; exact hfr
    · rw [hg' 22 (by decide)]; exact h22
  rcases hal.2 with ⟨h0, -⟩ | ⟨hp0, hH, halign, hlive⟩
  · exact ⟨t, h, kk, kb, m, c, xs, hG', .inl ⟨by rw [g39]; exact h0, rfl⟩⟩
  -- the clone's words, kept by the leaf (the frame) and by `malloc`
  · rw [hrdi] at hH halign hlive
    have h544 : (BitVec.ofNat 64 544).toNat = 544 := rfl
    rw [h544] at hH halign hlive
    have hnb : NewBlk σ0 m0 σ' st2.data (reg st2.data .rax) 544 := newBlk_of_handed_rt hk01 hW1.1.2 hH
    have hxs : ∀ x ∈ xs, NewBlk σ0 m0 σ' st2.data x.1 x.2 := fun x hx =>
      newBlk_post (hSp1 x hx) hpost.toFree fun _ _ h => h
    obtain ⟨r, hr⟩ := swapLive_spare hW1.2.2.2.2.1
    have hdis := hpost.2.2.1.2.1
    unfold LiveDisjoint at hdis
    rw [hlive] at hdis
    have hpw : (formBlocks none ++ ((reg st2.data .rax, 544) :: xs)).Pairwise
        fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
      refine List.pairwise_cons.mpr ⟨fun x hx => (List.pairwise_cons.mp hdis).1 x
        (hr.symm.subset (List.mem_append_left _ hx)), ?_⟩
      exact hW1.2.2.2.2.2.2.1
    have hW2 := world_post hpre hSr hk01 hW1 hrsp hpost.toFree hal.2.2 hdf2 (G := fun _ => False) (fun a h => h.elim)
      (xs' := (reg st2.data .rax, 544) :: xs) ⟨r, hr, by rw [hlive]; exact (hr.cons _)⟩
      (fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ hnb) (hxs b)) hpw
    have hCl' : Clone m xs g'' st2.data := by
      obtain ⟨h29, hcw, hxs', h8, ha⟩ := hCl
      unfold Clone
      rw [hg' 28 (by decide), hg' 29 (by decide)]
      refine ⟨h29, fun i hi => ?_, hxs', h8, ha⟩
      have hm0 : m.length ≠ 0 := by omega
      have hx : (g' 28, 8 * m.length) ∈ xs := by rw [hxs']; simp [Buf.block, hm0]
      have hin : ∀ j < 8, InRegions (formBlocks none ++ xs) (off (g' 28) (8 * i) + BitVec.ofNat 64 j) :=
        fun j hj => ⟨_, List.mem_append_right _ hx, by
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact Clone.inRange_add (by omega)⟩
      have h1 : UsizeAt st'.data.dmem (off (g' 28) (8 * i)) m[i] :=
        Clone.usizeAt_congr (hm.sameOutside_within hA.wf hw) (hcw i hi) fun j hj hR => by
          have hf := frame_of_lim hA (rs0_of_std hc) hS hC (lim := [(0, 0, 8)]) (by decide) hR
          exact (world_byte hpre hS hA.kept hW (.inr (hin j hj))).2.2 (frame_stack hC hf.1 hf.2)
      refine Clone.usizeAt_congr hpost.2.2.2.1 h1 fun j hj hR => ?_
      obtain ⟨hmm, hno, hsr⟩ := world_byte hpre hS hk01 hW1 (.inr (hin j hj))
      rcases hR with h | h | h | h
      · exact hno h
      · exact hsr (callee_out hC hSr hrsp h).2.2
      · exact h
      · rw [Option.isNone_iff_eq_none.mp h] at hmm; cases hmm
    refine ⟨t, h, kk, kb, m, c, xs, hG', .inr
        ⟨by rw [g39]; exact hp0, by rw [g39]; exact halign 4 (by decide) (by decide),
      σ', by rw [g39]; exact hW2, hCl', fun b hb => ?_⟩⟩
    rw [g39] at hb
    exact (List.mem_cons.mp hb).elim (fun e => e ▸ hnb) (hxs b)

/-- **After the key's `memcpy`**: `self`'s root starts the search, or an empty `self` asks
`malloc(544)` for one. -/
theorem kc3_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kc3 (PCl rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) er (PEr rt σ0 m0 f g tf tg false) g'' st'
          (rtRel σ0.own) ∧
        μ .er g'' < μ .kc3 g') ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sn 544) (PSn rt σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .sn g'' < μ .kc3 g') st := by
  have hS : 368 ≤ S := by omega
  have hc : Std0 kc3 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKc3 ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the key's length `2^64 - 1`: more than its buffer's capacity
    exfalso
    obtain ⟨_, _, _, kb, m, _, _, _, _, hG, _, hCl, _⟩ := hA.p
    have hV := hG.2.2.2.1.1.1
    have h1 : CmpOp.apply .eq .W64 (g' 29) (BitVec.ofNat 64 18446744073709551615) = true := hcd.1
    rw [eq64, beq_iff_eq] at h1
    have hlen : m.length = 18446744073709551615 := by rw [← hCl.1, h1]; rfl
    have hlt : m.length < 2 ^ 63 := Nat.lt_of_le_of_lt hV.2.2.2.1 hV.2.2.2.2.1
    rw [hlen] at hlt
    exact absurd hlt (by decide)
  · exact (to_er hmal hSr hpre hA hc rfl hA.p (σ28 := []) (fun q hq => by cases hq) rfl hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hcd.2.1
          (p := .kc3) (by decide)).mono
      fun _ h => .inl h
  · exact .done _ (.inr ⟨_, to_sn hpre hS hA hc hA.p (σ28 := []) (fun q hq => by cases hq) rfl hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcd.1, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)

/-- **An empty key**: the clone the dangling `8` (28); `self`'s root starts the search, or an empty
`self` asks `malloc(544)` for one. -/
theorem k0_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) k0 (PK0 rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) er (PEr rt σ0 m0 f g tf tg false) g'' st'
          (rtRel σ0.own) ∧
        μ .er g'' < μ .k0 g') ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (sn 544) (PSn rt σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .sn g'' < μ .k0 g') st := by
  have hS : 368 ≤ S := by omega
  have hc : Std0 k0 = true := by decide +kernel
  obtain ⟨hP, h29⟩ := hA.p
  -- the key empty: its clone the dangling `8`
  have h8 : g' 28 = 8#64 := by
    obtain ⟨_, _, _, _, m, _, _, _, _, _, _, hCl, _⟩ := hP
    have hm : m.length = 0 := by rw [← hCl.1, h29]; rfl
    exact hCl.2.2.2.1 (List.eq_nil_of_length_eq_zero hm)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wK0 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact (to_er hmal hSr hpre hA hc rfl hP (σ28 := [(28, .lit 8)]) (fun q hq => by rw [List.mem_singleton.mp hq])
      ((show gOf _ _ 28 = 8#64 from rfl).trans h8.symm) hm hpc (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hcd.1 (p := .k0) (by decide)).mono fun _ h => .inl h
  · exact .done _ (.inr ⟨_, to_sn hpre hS hA hc hP (σ28 := [(28, .lit 8)])
        (fun q hq => by rw [List.mem_singleton.mp hq])
      ((show gOf _ _ 28 = 8#64 from rfl).trans h8.symm) hm hpc (by decide +kernel) (by decide +kernel)
          (by decide +kernel) hcd.1, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
