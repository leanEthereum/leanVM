module

public import X86.Cfg.SimBoundaryEnd

/-!
# `boundary_blocks`: the exit and the contract

`spec`: `Cfg.spec` over the eight cuts, from `At2.entry2`.
-/

namespace X86.Cfg.Boundary

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Layout_boundary_blocks_9b0efd2c (code jumps)

@[expose] public section

/-- The entry's label regions. -/
def labE : List (Label × Nat) := [(lAnon, 32), (lCpi, 4)]

section
variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

omit [AllocModel] [XHostV] in
theorem w_nw {w s N c c' : Nat} (hc : c' ≤ c) (h : w + (s + c) ≤ N) : w + (s + c') ≤ N := by omega

omit [AllocModel] [XHostV] in
theorem fr_in {a w r s lo hi F T : Nat} (hw : w = r - (s + T)) (hF : F ≤ T) (hs : s + T ≤ r)
    (h1 : r - F + lo ≤ a) (h2 : a < r - F + hi) (hhi : hi ≤ F) : w ≤ a ∧ a < w + (s + T) := by omega

/-- A block of the exit, from its region `r`. -/
theorem blkExit {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtB k m 7 g st)
    (hm : Match ((node 7).envAt k g st.data) wM4.S1 st'.data) {r j n : Nat} (hr : cM4.rs[r]? = some (j, n))
    (hrb : r ∈ cM4.born) (hl : live st.data.dmem (g j) = some n) :
    live st'.data.dmem (g j) = some n ∧ Mapped st'.data.dmem (g j) n ∧ NoWrap (g j) n ∧ Apart (g j) n base size ∧
      ∀ i < n, m.dmem.get? (g j + BitVec.ofNat 64 i) = none := by
  have hb := base_of hr g
  have hk := hm.kept hA.wf
  exact ⟨(live_leaf hA hm (lim := [(1, 0, 24), (5, 0, 240), (7, 0, 160), (0, 0, 128)]) ww0.2.2.2.2.2.2.2.2
    (by decide +kernel) _).trans hl, fun i hi => hk _ (hA.wf.mapped r _ _ hb i hi), hA.wf.noWrap r _ _ hb,
    hA.outer r _ _ hb _ (reg_mem m), hA.born r hrb _ _ hb⟩

/-- **The exit**: the result's words, the blocks, the frame. -/
theorem cut7 (hp : Placed code k) (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState} (hA : AtB k m 7 g st) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨hlk, hff, h27, h26, h28, h29, h30⟩ := hA.p
  have hw := hpre.win
  refine hA.walk hp wM4 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => (trapNull (c := node 7) (r := 7) rfl hc.1 h30.1).elim,
    fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpc2, hsp2, hsv, hso⟩ := hA.exit hm hpc okX
  obtain ⟨hWn, hFn⟩ := frame_nat hw
  have hsp := hw.sp
  have hwn := hw.nw
  unfold NoWrap at hwn
  have hreg : ∀ r j n, cM4.rs[r]? = some (j, n) → (cM4.regions g)[r]? = some (g j, n) := fun r j n h => base_of h g
  refine ⟨hpc2, hsp2, g, hA.fixed.regs, hA.fixed.base_eq, ?_, ?_, hff, h27, ?_, ?_, ?_, ?_, hsv⟩
  · have := hA.m.labels lAnon 2 rfl
    rwa [Env.base_eq (env := (node 7).envAt k g st.data) (hreg 2 18 32 rfl)] at this
  · have := hA.m.labels lCpi 3 rfl
    rwa [Env.base_eq (env := (node 7).envAt k g st.data) (hreg 3 19 4 rfl)] at this
  · intro q hq
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact blkExit hA hm (r := 4) rfl (by decide) h26
    · exact blkExit hA hm (r := 5) rfl (by decide) h28.2
    · exact blkExit hA hm (r := 6) rfl (by decide) h29.2
    · exact blkExit hA hm (r := 7) rfl (by decide) h30.2
  · intro w hw' i hi
    obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (σ := []) (ex := []) (A := cM4.toCut) (B := cX.toCut)
      (g' := g) (d' := st'.data) (ret' := 0) (fun _ _ => rfl) hm (List.all_eq_true.mp okXw w hw')
    rw [hb]
    exact hby i hi
  · intro q hq
    rw [live_leaf hA hm (lim := [(1, 0, 24), (5, 0, 240), (7, 0, 160), (0, 0, 128)]) ww0.2.2.2.2.2.2.2.2
      (by decide +kernel) q]
    exact hlk q hq
  · refine hso.mono fun a ha => ?_
    rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ⟨o, ho, hin⟩
    · have hb' : (cM4.regions g)[q.1]? = some (b, sz) := hb
      have hnw := hA.wf.noWrap q.1 b sz hb
      have hq' : q ∈ cM4.dirty ++ [(1, 0, 24), (5, 0, 240), (7, 0, 160), (0, 0, 128)] := hq
      simp only [cM4, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      have hbr : ∀ {r j n : Nat}, cM4.rs[r]? = some (j, n) → (cM4.regions g)[r]? = some (b, sz) → b = g j ∧ sz = n :=
        fun h1 h2 => by
          rw [base_of h1 g, Option.some.injEq, Prod.mk.injEq] at h2
          exact ⟨h2.1.symm, h2.2.symm⟩
      have hF17 : (g 17).toNat = (rspOf m).toNat - 128 := by rw [hA.fixed.base_eq, hFn]
      have hfr : ∀ {lo hi : Nat}, (cM4.regions g)[0]? = some (b, sz) → b.toNat + lo ≤ a.toNat →
          a.toNat < b.toNat + hi → hi ≤ 128 → InRange (W m) (stack + 328) a := fun h0 h1 h2 hhi => by
        have hbe := (hbr (r := 0) rfl h0).1
        rw [hbe, hF17] at h1 h2
        have hwn' : (W m).toNat + (stack + 336) ≤ 2 ^ 64 := by
          have := hwn
          rw [Nat.add_assoc, Nat.add_assoc] at this
          exact this
        rw [inRange_iff (x := W m) (w_nw (c := 336) (c' := 328) (by decide) hwn')]
        have hsp' : stack + 328 ≤ (rspOf m).toNat := by
          have := hsp
          rw [Nat.add_assoc] at this
          exact this
        exact fr_in (F := 128) hWn (by decide) hsp' h1 h2 hhi
      have hbk : ∀ {r j n lo hi : Nat}, cM4.rs[r]? = some (j, n) → (cM4.regions g)[r]? = some (b, sz) →
          (j, n) ∈ blocks → b.toNat + lo ≤ a.toNat → a.toNat < b.toNat + hi → hi ≤ n →
          ∃ q ∈ blocks, InRange (g q.1) q.2 a := fun h0 h0' hj h1 h2 hhi => by
        obtain ⟨hbe, hse⟩ := hbr h0 h0'
        rw [hbe] at hnw h1 h2
        rw [hse] at hnw
        exact ⟨_, hj, inR hnw h1 h2 hhi⟩
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inr (hfr hb' h1 h2 (by decide))))
      · exact .inr (.inl (hbk (r := 4) rfl hb' (by decide) h1 h2 (by decide)))
      · exact .inr (.inl (hbk (r := 5) rfl hb' (by decide) h1 h2 (by decide)))
      · exact .inr (.inl (hbk (r := 6) rfl hb' (by decide) h1 h2 (by decide)))
      · exact .inr (.inl (hbk (r := 7) rfl hb' (by decide) h1 h2 (by decide)))
      · obtain ⟨hbe, hse⟩ := hbr (r := 1) rfl hb'
        rw [hbe, show g 5 = outOf m from hA.fixed.regs .rdi] at hnw h1 h2
        rw [hse] at hnw
        exact .inl (inR hnw h1 h2 (Nat.le_refl _))
      · exact .inr (.inl (hbk (r := 5) rfl hb' (by decide) h1 h2 (by decide)))
      · exact .inr (.inl (hbk (r := 7) rfl hb' (by decide) h1 h2 (by decide)))
      · exact .inr (.inr (.inr (hfr hb' h1 h2 (by decide))))
    · simp only [O, allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · right; right; right
        exact hin.mono (by omega)
      · right; right; left; exact hin

omit [AllocModel] in
/-- The entry's regions. -/
theorem regE : c0.regions (entryG m 128 labE) =
    [(rspOf m - BitVec.ofNat 64 128, 136), (reg m .rdi, 24), (aT, 32), (cT, 4)] := rfl

/-- **The contract** of `cpu::layout::boundary_blocks`. -/
theorem spec (hp : Placed code k) (hg : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hw := hpre.win
  obtain ⟨hWn, hFn⟩ := frame_nat hw
  have hsp := hw.sp
  have hwn : (W m).toNat + (stack + 200 + 128 + 8) ≤ 2 ^ 64 := hw.nw
  have hwg : Apart (W m) (stack + 200 + 128 + 8) base size := hw.g
  unfold Apart at hwg
  have hFnw : NoWrap (rspOf m - BitVec.ofNat 64 128) 136 := by unfold NoWrap; omega
  have hmapB : ∀ {x : BitVec 64} {bs : List UInt8}, BytesAt m.dmem x bs → Mapped m.dmem x bs.length :=
    fun h i hi => by rw [h i hi]; rfl
  have hwf : (c0.envAt k (entryG m 128 labE) m).WF := by
    apply Env.wf_of
    · show AllOf _ (c0.regions (entryG m 128 labE))
      rw [regE]
      exact ⟨⟨hpre.fMap, hFnw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hmapB hpre.aAt, hpre.aNw⟩, ⟨hmapB hpre.cAt, hpre.cNw⟩, trivial⟩
    · show List.Pairwise _ (c0.regions (entryG m 128 labE))
      rw [regE]
      refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun _ h => by cases h)
        .nil)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact apart_frame hw hpre.oW
        · exact apart_frame hw hpre.aW
        · exact apart_frame hw hpre.cW
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hpre.aO.symm
        · exact hpre.cO.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact hpre.ac
  have hE : AtB k m 0 (entryG m 128 labE) ⟨m, Host.addrOf k⟩ := by
    refine At2.entry2 hwf ?_ ?_ hw.onw rfl
    · intro w hw' i hi
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hw'
      have ha : BytesAt (c0.envAt k (entryG m 128 labE) m).mem0 ((c0.envAt k (entryG m 128 labE) m).base 2) aBytes :=
        hpre.aAt
      have hc : BytesAt (c0.envAt k (entryG m 128 labE) m).mem0 ((c0.envAt k (entryG m 128 labE) m).base 3) cBytes :=
        hpre.cAt
      have ka := known_of_ok ha (ks := [⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .lit 0⟩, ⟨2, 24, 8, .lit 0⟩])
        (by decide)
      have kc := known_of_ok hc (ks := [⟨3, 0, 4, .lit 0x80005⟩]) (by decide)
      rcases hw' with rfl | rfl | rfl | rfl | rfl
      · exact ka _ List.mem_cons_self i hi
      · exact ka _ (by simp) i hi
      · exact ka _ (by simp) i hi
      · exact ka _ (by simp) i hi
      · exact kc _ List.mem_cons_self i hi
    · intro r b n hb0 o ho
      have hb : (c0.regions (entryG m 128 labE))[r]? = some (b, n) := hb0
      rw [regE] at hb
      simp only [O, allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      have oW := hpre.oW
      have oG := hpre.oG
      have aW := hpre.aW
      have aG := hpre.aG
      have cW := hpre.cW
      have cG := hpre.cG
      unfold Apart at oW oG aW aG cW cG ⊢
      unfold outOf at oW oG
      unfold W at hWn oW aW cW hwg
      rcases ho with rfl | rfl <;> simp only <;>
      (match r, hb with
        | 0, hb => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
                   obtain ⟨rfl, rfl⟩ := hb; omega
        | 1, hb => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                     Prod.mk.injEq] at hb
                   obtain ⟨rfl, rfl⟩ := hb; omega
        | 2, hb => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                     Prod.mk.injEq] at hb
                   obtain ⟨rfl, rfl⟩ := hb; omega
        | 3, hb => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                     Prod.mk.injEq] at hb
                   obtain ⟨rfl, rfl⟩ := hb; omega
        | _ + 4, hb => simp at hb)
  exact Cfg.spec node (fact m) (fun j _ _ => 8 - j) (Q := Ret m) (fun j g st h => match j, h with
    | 0, h => cut0 hp hpre hg h
    | 1, h => cut1 hp h
    | 2, h => cut2 hp hpre hmal h
    | 3, h => cut3 hp hpre hga h
    | 4, h => cut4 hp hpre hmal h
    | 5, h => cut5 hp hpre hmal h
    | 6, h => cut6 hp hpre hmal h
    | _ + 7, h => X86.Eventually.mono (cut7 hp hpre h) fun _ h => .inl h) hE

end

end

end X86.Cfg.Boundary
