module

public import X86.Auto.SiteMem
public import X86.Auto.SiteRet
public import X86.Auto.ViewGrpL

/-! Frozen tests: the allocation effect (`Fx`), the allocator and `memset` site rules' statements, `cells_c`,
`Eff.keepOn`, the groups through leaves and allocations (`GV.leaf`, `GV.fresh`), the push-join (`Sep.siteE`),
`call_pre` on a view structure, the call rules `At2H.callGF` and `At2H.mallocG` (their statements). -/

namespace X86.Auto.Tests.SiteT

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)

section
variable [AllocModel] {d d1 d2 : DataMem} {own ro F C C0 E : List Rng}

/-- An allocation is a move of any groups; its block joins the views. -/
example {p : BitVec 64} {n : Nat} (hx : Fx d d1 p n F) (hn : 0 < n) : Mov d d1 C C F := hx.mov hn C

example {p : BitVec 64} {n : Nat} {x y : Rng} (hx : Fx d d1 p n [x]) (hS : Sep d [x, y] ro) :
    Sep d1 ([x, y] ++ [(p, n)]) ro ∧ SameOn d d1 y := by
  obtain ⟨h1, h2, -⟩ := hx.sep hS (I := [0]) (.cons ⟨_, rfl, wi_refl _⟩ .nil)
  exact ⟨h1, h2 1 y rfl (by decide)⟩

example {p : BitVec 64} {n : Nat} (hx : Fx d1 d2 p n F) (hk : Kept d d1) : Fresh d d2 p n := hx.since hk

/-- Cells inside cells by root, offsets by `bv_lin`. -/
example {r q : BitVec 64} {s : Nat} (h : s + 100 ≤ r.toNat) (hn : NoWrap (r - BitVec.ofNat 64 (s + 100)) (s + 108))
    (hq : NoWrap q 64) :
    ∀ a, InC [(r - BitVec.ofNat 64 96, 16), (q + BitVec.ofNat 64 8, 8), (r - BitVec.ofNat 64 40, 8)] a →
      InC [(q, 64), (r - BitVec.ofNat 64 (s + 100), s + 108)] a := by
  cells_c [h, hn, hq]

/-- A cell apart from every changed cell and the registry is unchanged. -/
example {c x : Rng} (he : Eff d d1 [x]) (hm : Mapped d c.1 c.2) (hn : NoWrap c.1 c.2) (hr : Apart c.1 c.2 base size)
    (hx : NoWrap x.1 x.2) (hap : Ap c x) : SameOn d d1 c :=
  he.keepOn hm hn hr fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨hx, hap⟩

/-- A leaf and an allocation over the hints' group. -/
example {v : BitVec 64} {hs : List Strm} {x : Rng} (hV : GV d [x] ro [Grp.hints v hs])
    (hso : SameOutside d d1 fun a => ∃ c ∈ [x], In c a) (hk : Kept d d1) :
    GV d1 [x] ro [Grp.hints v hs] ∧ Mov d d1 (hintsCells d v hs) (hintsCells d1 v hs) [x] :=
  have h := hV.leafMH (I := [0]) (.cons ⟨_, rfl, wi_refl _⟩ .nil) hso hk
  ⟨h.1, h.2.1⟩

example {v : BitVec 64} {hs : List Strm} {x : Rng} {p : BitVec 64} {n : Nat} (hV : GV d [x] ro [Grp.hints v hs])
    (hx : Fx d d1 p n [x]) : GV d1 ([x] ++ [(p, n)]) ro [Grp.hints v hs] :=
  (hV.freshMH hx (I := [0]) (.cons ⟨_, rfl, wi_refl _⟩ .nil)).1

/-- Push-join: an owned block moved into the groups by a callee. -/
example {x : Rng} (hS : Sep d1 ([x] ++ E ++ C) ro) (hm0 : Mov d d1 C0 C [x])
    (hE : ∀ a, InC E a → InC C0 a ∨ d.get? a = none) {C' : List Rng}
    (hm : Mov d1 d2 (C ++ E) C' [x]) (hC : CellsOk d2 C') : Sep d2 ([x] ++ C') ro ∧ Mov d d2 C0 C' [x] := by
  obtain ⟨h1, h2, -⟩ := hS.siteE hm0 hE hm hC (I := [0]) (.cons ⟨_, rfl, wi_refl _⟩ .nil) fun _ h => h
  exact ⟨h1, h2⟩

end

/-- `call_pre` on a view structure: the `Sep` by `sep_c`, a pure field by a fact, an arithmetic field. -/
structure TPre [AllocModel] (d : DataMem) (r : BitVec 64) : Prop where
  sep : Sep d [(r - BitVec.ofNat 64 96, 16), (r - BitVec.ofNat 64 40, 8)] []
  big : 100 ≤ r.toNat
  big' : r.toNat ≠ 0

example [AllocModel] {d : DataMem} {r : BitVec 64} (h : 100 ≤ r.toNat)
    (hS : Sep d [(r - BitVec.ofNat 64 100, 108)] []) : TPre d r := by
  call_pre hS facts [h] using [h]

section
variable [XHostV] [AllocModel] {k : Nat} {m0 mE : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState} {own ro H C0 E : List Rng}

/-- `At2H.callGF`'s statement: the J-free call with the leaf's FS base. -/
example (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hm0 : m0 = eraseM mE (InC (H ++ C0)))
    (hJ : J1 m0 J) (hw : AllocWin m0 fsz c) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) {clim : List (Nat × Nat × Nat)}
    {i : Nat} {cs : List (SBool × Bool)} (hok : callOkO [] fsz [] [] A B S clim = true) (hi : B.i = i)
    (hfoot : FootIn A k g st.data m0 fsz c S own) {Cf : DataMem → List Rng}
    (hG : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data →
      Sep st1.data.dmem (own ++ H ++ Cf st1.data.dmem) ro ∧ ∀ a, InC (Cf st1.data.dmem) a → InC C0 a ∨
        mE.dmem.get? a = none)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data (allocO m0 fsz c ++ J) S) →
      st1.data.df = m0.df → rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz → stack ≤ (rspOf st1.data).toNat →
      Mapped st1.data.dmem (rspOf st1.data - BitVec.ofNat 64 stack) (stack + 8) →
      NoWrap (rspOf st1.data - BitVec.ofNat 64 stack) (stack + 8) →
      Apart (rspOf st1.data - BitVec.ofNat 64 stack) (stack + 8) base size →
      st1.data.regs.fsBase = st.data.regs.fsBase → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      ∃ C2 F, Mov st1.data.dmem st2.data.dmem (Cf st1.data.dmem) C2 F ∧
        (∀ a, InC F a → InLim (A.envAt k g st.data) clim a ∨
          InRange (rspOf st1.data - BitVec.ofNat 64 stack) stack a ∨ InC H a) ∧
        (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧ st2.data.df = st1.data.df ∧
        P' (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data)
    (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1)
    (hfs : st1.data.regs.fsBase = st.data.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 :=
  At2H.callGF hA hm0 hJ hw hspec hok hi (K := stack) (by omega) hfoot hG hPc hB st1 hl hfs

/-- `At2H.mallocG`'s statement: the J-free `malloc` from an aligned frame. -/
example (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hJ : J1 m0 J) (hw : AllocWin m0 fsz c)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {i o : Nat} {cs : List (SBool × Bool)}
    (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call "malloc" i⟩ st1) {clim : List (Nat × Nat × Nat)}
    (hc : 0 < c) (hok : allocOk [] fsz o [] [] A B S clim = true) (hi : B.i = i)
    (hB : ∀ st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Success MallocPost st1.data st2.data →
      Fx st1.data.dmem st2.data.dmem (reg st2.data .rax) (reg st1.data .rdi).toNat
        [(rspOf st1.data - BitVec.ofNat 64 stack, stack)] →
      rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH [] [] [] A B (relinE [] A.toCut B.toCut S)
          (A.envAt k g st.data) st2.data) st2.data) = [(reg st2.data .rax, (reg st1.data .rdi).toNat)] ∧
        P' (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m0 J' ∧ At2H k m0 fsz (allocO m0 fsz c ++ J') B P'
      (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 :=
  At2H.mallocG hA hJ hw hmal hl hB hc hok hi

end

end X86.Auto.Tests.SiteT
