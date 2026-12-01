module

public import X86.Auto.PoolWrap
public import X86.Cfg.Sim3Own

/-!
# A `map_collect` wrapper with no allocation (`for_each` over the caller's buffers)

`map_collect::<(), _>` builds `Vec::<()>::new()` (capacity 0, dangling pointer 1, length `n`), copies the closure to
the frame (`cb` bytes, or the word RDX itself), writes the dangling pointer after it, calls
`dispatch(n, call, &data)` and sets the length. The tasks write the caller's buffers, named by the closure: an
arbitrary `Family` `F m`, no `SlotsFam`.

The cuts run over the entry with the outputs erased (`At2H.erase`, `X := Out m`): their bytes are the one-byte outer
ranges `xJ`, which `dispatch` may write (`At2H.callDispatch`). `NAW.spec`: the wrapper's code facts (`NAW.ok`, one
`decide +kernel`), `dispatch`'s contract (`DispSpecX D X`), and what the caller knows of the family at `dispatch`'s
entry (`ND`): `PreF`, the entry condition, the outputs inside `Out m`, the family's result `Rel`.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit
open X86.End (dispatchLabel stackWin)

@[expose] public section

/-- **A no-allocation wrapper's code**: the function, its stops, its frame, the entry's call return, the template
back from `dispatch`, whether the closure is the word RDX, the header's capacity word and pointer word (also the
data's word after the closure). -/
structure NAW where
  code : List Directive
  jumps : List (Nat × Nat)
  stops : List Nat
  fsz : Nat
  ret0 : Nat
  cD : Cut2H
  cp : Bool := false
  cap : Nat := 0
  ptr : Nat := 1

namespace NAW

variable (N : NAW) (cb : Nat) (task : Label)

/-- The entry. -/
def cE : Cut2H := { toCut2 := Cut2.entry N.fsz (MCW.rest cb N.cp) [] [] N.ret0 }

/-- **The entry's leaf**: `dispatch` called with `n` in RDI, the task, the data at the frame's RSP, the header's
words and the data's buffer word the constants; the closure written. -/
def eLeaf (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == dispatchLabel && i == N.cD.i && callOkO MCW.named N.fsz [] [] (N.cE cb) N.cD lf.S [] &&
      ((N.cE cb).dirty ++ limOf lf.S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt (N.cE cb).toCut q.1)) &&
      lf.S.reg .rsi == some (.un .trunc .W32 (.label task)) && lf.S.reg .rdx == some (.ptr 0 8) &&
      lf.S.regions[0]? == some (N.fsz + 8) && lf.S.regions[1]? == some 24 && MCW.linReg lf.S .rdi (.var 4) &&
      linEq (loadSym lf.S.mem 0 (8 + cb) 8) (.lit N.ptr) && linEq (loadSym lf.S.mem 1 0 8) (.lit N.cap) &&
      linEq (loadSym lf.S.mem 1 8 8) (.lit N.ptr) && MCW.cloOk N.cp cb lf.S.mem &&
      linEq (sv (infer MCW.named (exOf [] []) (N.cE cb).toCut N.cD.toCut
        (relinE MCW.named (N.cE cb).toCut N.cD.toCut lf.S)) 18) (.var 4)
  | _ => false

/-- **The return's leaves**: the header's capacity and pointer kept, its length `n`. -/
def rLeaf (lf : Leaf) : Bool := match lf.stop with
  | .ret a => retOkW N.fsz N.cD lf.S a [1] &&
      (limOf lf.S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt N.cD.toCut q.1)) &&
      lf.S.regions[1]? == some 24 && loadSym lf.S.mem 1 0 8 == .load 1 0 8 && loadSym lf.S.mem 1 8 8 == .load 1 8 8 &&
      linEq (loadSym lf.S.mem 1 16 8) (.var 18)
  | _ => false

/-- **The wrapper's code facts**, decided. -/
def ok : Bool :=
  N.cD.rs == (17, N.fsz + 8) :: MCW.rest cb N.cp && N.cD.heap.isEmpty && N.cD.hregs.isEmpty &&
    decide (cb + 16 ≤ N.fsz + 8) && decide (N.fsz % 16 = 0) && (!N.cp || decide (cb = 8)) &&
    walkAll N.code N.jumps N.stops (N.cE cb) (N.eLeaf cb task) &&
    walkAll N.code N.jumps N.stops N.cD N.rLeaf

end NAW

/-- `NAW.ok`'s conjuncts. -/
structure NAW.Facts (N : NAW) (cb : Nat) (task : Label) : Prop where
  rsD : N.cD.rs = (17, N.fsz + 8) :: MCW.rest cb N.cp
  hpD : N.cD.heap = []
  hrD : N.cD.hregs = []
  cbf : cb + 16 ≤ N.fsz + 8
  f16 : N.fsz % 16 = 0
  cb8 : N.cp = true → cb = 8
  wE : walkAll N.code N.jumps N.stops (N.cE cb) (N.eLeaf cb task) = true
  wD : walkAll N.code N.jumps N.stops N.cD N.rLeaf = true

theorem NAW.facts {N : NAW} {cb : Nat} {task : Label} (h : N.ok cb task = true) : N.Facts cb task := by
  simp only [NAW.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, Bool.or_eq_true,
    Bool.not_eq_true', and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun hc => h6.resolve_left (by rw [hc]; decide), h7, h8⟩

/-! ## The contract -/

/-- **The wrapper's precondition**: its frame and header (window `c`), the read-only ranges `rl` (the closure's
source among them unless the closure is RDX itself), the task's code below `2^32`. -/
structure NAPre [XHostV] [AllocModel] (N : NAW) (cb : Nat) (task : Label) (rl : List (BitVec 64 × Nat)) (c : Nat)
    (m : MachineData) : Prop where
  w : MCWin N.fsz c m
  ro : ROk N.fsz c m rl
  clo : 0 < cb → N.cp = false → (reg m .rdx, cb) ∈ rl
  lab : (Labels.label task).toBitVec.toNat < 2 ^ 32

/-- **The outputs** `X` (the caller's buffers): data memory at the entry, apart from the header, the stack window, the
closure's source and the registry. -/
structure NAOut [AllocModel] (fsz c cb : Nat) (cp : Bool) (m : MachineData) (X : BitVec 64 → Prop) : Prop where
  map : ∀ p, X p → (m.dmem.get? p).isSome
  hdr : ∀ p, X p → ¬ InRange (outOf m) 24 p
  win : ∀ p, X p → ¬ InRange (winBase m fsz c) (stack + c + fsz + 8) p
  rg : ∀ p, X p → ¬ InRange base size p
  clo : cb ≠ 0 → cp = false → ∀ p, X p → ¬ InRange (reg m .rdx) cb p

/-- **What `dispatch`'s entry `d` knows** at a wrapper entered at `m`: the frame's RSP, only the header and the stack
window changed, the data (the closure as at `m`, the header's constant words, the buffer word). -/
structure ND [XHostV] [AllocModel] (N : NAW) (cb : Nat) (task : Label) (c : Nat) (m d : MachineData) : Prop where
  rsp : rspOf d = rspOf m - BitVec.ofNat 64 N.fsz
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem fun a => InRange (outOf m) 24 a ∨
    InRange (winBase m N.fsz c) (stack + c + N.fsz + 8) a
  fs : d.regs.fsBase = m.regs.fsBase
  data : dataOf d = rspOf d + 8#64
  n : nOf d = nIn m
  call : reg d .rsi = (Labels.label task).toBitVec
  clo : if N.cp = true then word d.dmem (dataOf d) = reg m .rdx else
    ∀ i < cb, d.dmem.get? (dataOf d + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i)
  cap : word d.dmem (outOf m) = BitVec.ofNat 64 N.cap
  ptr : ptrOf m d.dmem = BitVec.ofNat 64 N.ptr
  buf : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = BitVec.ofNat 64 N.ptr

theorem ND.dispEntry [XHostV] [AllocModel] {N : NAW} {cb : Nat} {task : Label} {c : Nat} {m d : MachineData}
    (h : ND N cb task c m d) : DispEntry N.fsz c m d :=
  ⟨h.rsp, h.kept, h.same.mono fun _ ha => ha.elim .inl fun h => .inr (.inl h), h.fs⟩

/-- **`map_collect`'s return** with no allocation: the `Vec` `(cap, ptr, n)`, the family's result `Rel` (about the
outputs `Out m`), only the header, the stack window, the registry, bytes not data memory at the entry and the outputs
written, `Saved`. -/
structure NPost [AllocModel] (cap ptr fsz c : Nat) (Out : MachineData → BitVec 64 → Prop)
    (Rel : MachineData → DataMem → Prop) (m m' : MachineData) : Prop where
  cap : word m'.dmem (outOf m) = BitVec.ofNat 64 cap
  ptr : ptrOf m m'.dmem = BitVec.ofNat 64 ptr
  len : word m'.dmem (outOf m + 16#64) = reg m .rsi
  rel : Rel m m'.dmem
  reg : live m'.dmem = live m.dmem
  frame : SameOutside m.dmem m'.dmem fun a => InRange (outOf m) 24 a ∨
    InRange (winBase m fsz c) (stack + c + fsz) a ∨ InRange base size a ∨ m.dmem.get? a = none ∨ Out m a
  saved : Saved m m'

/-- Back from `dispatch`: `n`, the header's constant words, the family's result, the registry and the outputs kept. -/
def NAW.InvN [AllocModel] (N : NAW) (X : BitVec 64 → Prop) (Rel : DataMem → Prop) (m : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = reg m .rsi ∧ word d.dmem (outOf m) = BitVec.ofNat 64 N.cap ∧ ptrOf m d.dmem = BitVec.ofNat 64 N.ptr ∧
    Rel d.dmem ∧ live d.dmem = live m.dmem ∧ ∀ a, X a → (d.dmem.get? a).isSome

/-! ## The entry, outputs erased -/

section
variable [XHostV] [AllocModel] {N : NAW} {cb c k D S : Nat} {task : Label} {m : MachineData}
  {rl : List (BitVec 64 × Nat)}

omit [XHostV] in
/-- **The frame's window over the erased entry**: the outputs miss the window and the header. -/
theorem MCWin.erase {fsz : Nat} {X : BitVec 64 → Prop} (hW : MCWin fsz c m)
    (hwin : ∀ a, InRange (winBase m fsz c) (stack + c + fsz + 8) a → ¬ X a)
    (hhdr : ∀ a, InRange (outOf m) 24 a → ¬ X a) : MCWin fsz c (eraseM m X) where
  win := { sp := hW.win.sp, map := fun i hi => by
              change ((eraseM m X).dmem.get? (winBase m fsz c + BitVec.ofNat 64 i)).isSome = true
              rw [eraseM_out (hwin _ (DispatchKit.inRange_self hW.win.nw (by omega)))]
              exact hW.win.map i hi
           nw := hW.win.nw, g := hW.win.g, df := hW.win.df }
  map := fun i hi => by
    change ((eraseM m X).dmem.get? (winBase m fsz c + BitVec.ofNat 64 i)).isSome = true
    rw [eraseM_out (hwin _ (DispatchKit.inRange_self hW.win.nw hi))]
    exact hW.map i hi
  al := hW.al
  oMap := fun i hi => by
    change ((eraseM m X).dmem.get? (outOf m + BitVec.ofNat 64 i)).isSome = true
    rw [eraseM_out (hhdr _ (DispatchKit.inRange_self hW.oNw hi))]
    exact hW.oMap i hi
  oNw := hW.oNw
  oW := hW.oW
  oG := hW.oG

omit [XHostV] [AllocModel] in
/-- The return address read over the erased entry: the outputs miss its slot. -/
theorem retOf_erase {X : BitVec 64 → Prop} (hX : ∀ i < 8, ¬ X (rspOf m + BitVec.ofNat 64 i)) :
    X86.retOf (eraseM m X) = X86.retOf m := by
  unfold X86.retOf
  change Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (eraseM m X).dmem (rspOf m) 8).getD 0)) = _
  rw [loadInt_congr (fun i hi => eraseM_out (hX i hi))]

/-- **The entry's template holds at the entry.** -/
theorem NAW.entryAt (hpre : NAPre N cb task rl c m) :
    At2H k m N.fsz (allocO m N.fsz c ++ []) (N.cE cb) (fun _ _ => True) (entryG m N.fsz [])
      ⟨m, Host.addrOf k⟩ := by
  by_cases h0 : cb = 0 ∨ N.cp = true
  · have hr : MCW.rest cb N.cp = [(5, 24)] := by simp [MCW.rest, h0]
    unfold NAW.cE
    rw [hr]
    exact mcEntry hpre.w
  · have hr : MCW.rest cb N.cp = [(5, 24), (3, cb)] := by simp [MCW.rest, h0]
    have hx := hpre.clo (Nat.pos_of_ne_zero fun h => h0 (.inl h)) (Bool.eq_false_iff.mpr fun h => h0 (.inr h))
    unfold NAW.cE
    rw [hr]
    exact mcEntryC hpre.w (hpre.ro.map _ hx) (hpre.ro.nw _ hx) (hpre.ro.out _ hx) (hpre.ro.win _ hx)
      (hpre.ro.reg _ hx)

omit [XHostV] [AllocModel] in
/-- A range of the frame (from its base, `len ≤ fsz + 8` bytes) lies in the wrapper's stack window. -/
theorem frame_in_win [AllocModel] {fsz c len : Nat} {m : MachineData} (hW : MCWin fsz c m) (hl : len ≤ fsz + 8)
    {a : BitVec 64} (ha : InRange (rspOf m - BitVec.ofNat 64 fsz) len a) :
    InRange (winBase m fsz c) (stack + c + fsz + 8) a := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hf : (rspOf m - BitVec.ofNat 64 fsz).toNat = (rspOf m).toNat - fsz := toNat_below (by omega)
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have hnw' : NoWrap (rspOf m - BitVec.ofNat 64 fsz) len := by
    unfold NoWrap
    rw [hf]
    omega
  have := (inRange_iff hnw').mp ha
  rw [hf] at this
  exact (inRange_iff hW.win.nw).mpr (by omega)

omit [XHostV] in
/-- The outputs miss the return address's slot (it lies in the stack window). -/
theorem xr_of {fsz c cb : Nat} {cp : Bool} {X : BitVec 64 → Prop} (hW : MCWin fsz c m)
    (hO : NAOut fsz c cb cp m X) : ∀ i < 8, ¬ X (rspOf m + BitVec.ofNat 64 i) := by
  intro i hi hxa
  apply hO.win _ hxa
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have h1 : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
  exact (inRange_iff hW.win.nw).mpr (by omega)

/-- **The entry's leaf, the outputs `X` erased**: `dispatch` called, back at `N.cD` with the header's words, the
family's result and the outputs kept. -/
theorem NAW.entry {X : BitVec 64 → Prop} {F : MachineData → Family} {Xe : Family → MachineData → Prop}
    {Rel : DataMem → Prop} (hp : Placed N.code k) (hx : ExtFs) (hF : N.Facts cb task)
    (hpre : NAPre N cb task rl (D + S) m) (hO : NAOut N.fsz (D + S) cb N.cp m X) (hd : DispSpecX D Xe)
    (hS : (F m).S = S) (hPre : ∀ d, ND N cb task (D + S) m d → PreF D (F m) d)
    (hXe : ∀ d, ND N cb task (D + S) m d → Xe (F m) d)
    (hOut : ∀ d, ND N cb task (D + S) m d → ∀ p, (F m).out d 0 (nOf d) p → X p)
    (hRel : ∀ d d', ND N cb task (D + S) m d → Post D (F m) d d' → Rel d'.dmem) :
    Eventually (stepX) (fun st => ∃ J, J1 (eraseM m X) J ∧ ∃ g, At2H k (eraseM m X) N.fsz
      (allocO m N.fsz (D + S) ++ J) N.cD (NAW.InvN N X Rel m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := NAW.entryAt (k := k) hpre
  have hW' : MCWin N.fsz (D + S) (eraseM m X) :=
    hpre.w.erase (fun a ha hxa => hO.win a hxa ha) (fun a ha hxa => hO.hdr a hxa ha)
  have hXr := xr_of hpre.w hO
  have hrs : (N.cE cb).rs = (17, N.fsz + 8) :: MCW.rest cb N.cp := by
    unfold NAW.cE MCW.rest
    split <;> rfl
  have hr0 : (N.cE cb).rs[0]? = some (17, N.fsz + 8) := rfl
  have hr1 : (N.cE cb).rs[1]? = some (5, 24) := by
    unfold NAW.cE MCW.rest
    split <;> rfl
  have hH : (N.cE cb).heap = [] := rfl
  have g17 : entryG m N.fsz [] 17 = rspOf m - BitVec.ofNat 64 N.fsz := Fixed.frame hE.fixed
  have hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((N.cE cb).regions (entryG m N.fsz []))[r]? = some (b, n) →
      ∀ a, InRange b n a → ¬X a := by
    intro r b n hb a ha hxa
    rw [Cut.regions_get] at hb
    obtain ⟨q, hq, hqb⟩ := Option.map_eq_some_iff.mp hb
    have hmem : q ∈ (N.cE cb).rs := List.mem_of_getElem? hq
    rw [hrs] at hmem
    simp only [MCW.rest, List.mem_cons] at hmem
    simp only [Prod.mk.injEq] at hqb
    obtain ⟨hq1, hq2⟩ := hqb
    rcases hmem with rfl | rfl | hmem
    · subst hq2
      change entryG m N.fsz [] 17 = b at hq1
      subst hq1
      rw [g17] at ha
      exact hO.win a hxa (frame_in_win hpre.w (Nat.le_refl _) ha)
    · subst hq2
      change entryG m N.fsz [] 5 = b at hq1
      subst hq1
      rw [Fixed.rdi hE.fixed] at ha
      exact hO.hdr a hxa ha
    · by_cases h0 : cb = 0 ∨ N.cp = true
      · simp [h0] at hmem
      · simp only [h0, ↓reduceIte, List.mem_singleton] at hmem
        subst hmem
        subst hq2
        change entryG m N.fsz [] 3 = b at hq1
        subst hq1
        have g3 : entryG m N.fsz [] 3 = reg m .rdx := hE.fixed.regs .rdx
        change InRange (entryG m N.fsz [] 3) cb a at ha
        rw [g3] at ha
        exact hO.clo (fun h => h0 (.inl h)) (Bool.eq_false_iff.mpr fun h => h0 (.inr h)) a hxa ha
  have hXH : ∀ x ∈ (N.cE cb).H k (entryG m N.fsz []) m, ∀ a, InRange x.1 x.2 a → ¬ X a := by
    intro x hx
    simp [Cut2H.H, heapOf, hH] at hx
  have hE' : At2H k (eraseM m X) N.fsz (allocO m N.fsz (D + S) ++ xJ m X) (N.cE cb) (fun _ _ => True)
      (entryG m N.fsz []) ⟨m, Host.addrOf k⟩ := by
    have := At2H.erase hE hX hXr hXH
    rwa [List.append_nil] at this
  refine At2H.walkAll hx hp hE' hF.wE fun ⟨cs, S', s⟩ hf st1 hl hfs1 => ?_
  cases s with
  | call l i =>
    simp only [NAW.eLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf
    obtain ⟨rfl, rfl, hok, hlim, hsi, hdx, hS0, hS1, hdi, hG, hcap, hptr, hcopy, h18⟩ := hf
    unfold MCW.cloOk at hcopy
    simp only [Bool.or_eq_true, beq_iff_eq] at hcopy
    have hcbf := hF.cbf
    have hm := hl.1
    have hfc : frameCall (N.cE cb).toCut S' N.fsz = true := by
      simp only [callOkO, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hr := hE'.rsp_call hm hfc
    have hk := hE'.kept.trans (hm.kept hE'.wf)
    have hlimS : (limOf S').all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt (N.cE cb).toCut q.1)) = true := by
      have := hlim
      rw [List.all_append, Bool.and_eq_true] at this
      exact this.2
    obtain ⟨hsiv, hdxv⟩ := dispArgs hE' hr0 hm hr hsi hdx hpre.lab
    have hn : reg st1.data .rdi = reg m .rsi := by
      rw [MCW.linReg_eval hm hdi, At2H.ev_rsi hE]
    have hGw : word st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 (8 + cb)) = BitVec.ofNat 64 N.ptr := by
      rw [frameWord hE' hr0 hm hr hS0 (by omega), linEq_eval _ hG, ev_lit]
    have hcapw : word st1.data.dmem (outOf m) = BitVec.ofNat 64 N.cap := by
      have h0 : word st1.data.dmem (outOf m + BitVec.ofNat 64 0) = _ := hdrWord hE' hr1 hm hS1 (o := 0) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, linEq_eval _ hcap, ev_lit] at h0
      exact h0
    have hptrw : ptrOf m st1.data.dmem = BitVec.ofNat 64 N.ptr := by
      have h0 : word st1.data.dmem (outOf m + BitVec.ofNat 64 8) = _ := hdrWord hE' hr1 hm hS1 (o := 8) (by omega)
      rw [linEq_eval _ hptr, ev_lit] at h0
      exact h0
    have hsame : SameOutside m.dmem st1.data.dmem fun a => InRange (outOf m) 24 a ∨
        InRange (winBase m N.fsz (D + S)) (stack + (D + S) + N.fsz + 8) a :=
      fun a ha => hm.sameOutside_within hE'.wf (writesWithin_limOf S') a fun h =>
        ha ((inLim_mc hE' hW'.win hr0 hr1 hlimS h).elim (fun h => .inr h) .inl)
    have hclo : if N.cp = true then word st1.data.dmem (dataOf st1.data) = reg m .rdx else
        ∀ i < cb, st1.data.dmem.get? (dataOf st1.data + BitVec.ofNat 64 i) =
          m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) := by
      by_cases hq : N.cp = true
      · simp only [hq, ↓reduceIte]
        have hl1 : linEq (loadSym S'.mem 0 8 8) (.var 3) = true := by
          rcases hcopy with h | h
          · exact absurd (hF.cb8 hq) (by omega)
          · simpa [hq] using h
        have g3 : entryG m N.fsz [] 3 = reg m .rdx := hE.fixed.regs .rdx
        rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv,
          frameWord hE' hr0 hm hr hS0 (by omega), linEq_eval _ hl1, ev_var, vars_envAt, g3]
      · simp only [hq]
        intro i hi
        have hcb : cb ≠ 0 := by omega
        have hq' : N.cp = false := Bool.eq_false_iff.mpr hq
        have hcp' : copyOk S'.mem 0 8 2 0 cb = true := by
          rcases hcopy with h | h
          · exact absurd h hcb
          · simpa [hq'] using h
        have hx := hpre.clo (by omega) hq'
        have hr2 : (N.cE cb).rs[2]? = some (3, cb) := by rw [hrs]; simp [MCW.rest, hcb, hq']
        have hb0 : ((N.cE cb).regions (entryG m N.fsz []))[0]? = some (entryG m N.fsz [] 17, N.fsz + 8) := by
          rw [Cut.regions_get, hr0]
          rfl
        have hb2 : ((N.cE cb).regions (entryG m N.fsz []))[2]? = some (entryG m N.fsz [] 3, cb) := by
          rw [Cut.regions_get, hr2]
          rfl
        have hc := Match.copy hm hcp' hb0 (by omega) hb2 hi
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpre.ro.map _ hx i hi)
        have g3 : entryG m N.fsz [] 3 = reg m .rdx := hE.fixed.regs .rdx
        have g17' : entryG m N.fsz [] 17 = rspOf st1.data := by rw [hr, Fixed.frame hE'.fixed]
        rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv, ← g17', BitVec.add_assoc,
          ← BitVec.ofNat_add, hc, Nat.zero_add]
        show some ((m.dmem.get? (entryG m N.fsz [] 3 + BitVec.ofNat 64 i)).getD 0) = _
        rw [g3, hv]
        rfl
    have hND : ND N cb task (D + S) m st1.data :=
      { rsp := hr
        kept := fun a ha => by
          by_cases h : InRange (outOf m) 24 a ∨ InRange (winBase m N.fsz (D + S)) (stack + (D + S) + N.fsz + 8) a
          · have hxa : ¬ X a := fun hxa => h.elim (hO.hdr a hxa) (hO.win a hxa)
            exact hk a (by rw [eraseM_out hxa]; exact ha)
          · rw [hsame a h]
            exact ha
        same := hsame
        fs := hfs1
        data := hdxv
        n := by unfold nOf nIn; rw [hn]
        call := hsiv
        clo := hclo
        cap := hcapw
        ptr := hptrw
        buf := by
          rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv, BitVec.add_assoc,
            ← BitVec.ofNat_add]
          exact hGw }
    have hK' : D + (F m).S ≤ stack + (D + S) := by rw [hS]; omega
    have hJ : J1 (eraseM m X) (xJ m X) := J1.xJ
    have hof : ∀ p, (F m).out st1.data 0 (nOf st1.data) p → (eraseM m X).dmem.get? p = none := fun p h =>
      eraseM_none (hOut _ hND p h)
    have hEn : DispEntry N.fsz (D + S) (eraseM m X) st1.data :=
      dispEntry_of hE' hJ hW'.win hr0 hr1 hH (by simpa using hlim) hk (At2H.leafFoot hE' hm) hr hfs1
    have h18' : ∀ d2, gCH MCW.named [] [] (N.cE cb) N.cD (relinE MCW.named (N.cE cb).toCut N.cD.toCut S')
        ((N.cE cb).envAt k (entryG m N.fsz []) m) d2 18 = reg m .rsi := fun _ =>
      (gCH_lin (t := .var 4) (by decide) (by decide) h18).trans (At2H.ev_rsi hE)
    have hreg1 : live st1.data.dmem = live m.dmem := leafReg hW' hE' hr0 hr1 hlimS hm
    exact (At2H.callDispatch hd (F m) hE' hJ hW'.win hok rfl hK' hW'.al hF.f16 hl
      (fun _ _ _ _ => ⟨hPre _ hND, hXe _ hND⟩)
      (fun a ha => .inr (in_junk (R := fun _ => False) (eraseM_none (hOut _ hND a ha)) (hO.map a (hOut _ hND a ha))
        (fun h => h)))
      (fun st2 _ hq => by
        have hh : ∀ p, InRange (outOf m) 24 p → st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp =>
          post_header hW' hEn hK' hof hq hp
        refine ⟨h18' _, ?_, ?_, hRel _ _ hND hq, ?_, fun a hxa => ?_⟩
        · rw [← hcapw]
          exact word_congr fun i hi => hh _ (DispatchKit.inRange_self hW'.oNw (by omega))
        · rw [← hptrw]
          exact word_congr fun i hi => hh _ (inRange_off hW'.oNw (o := 8) (by omega))
        · exact (post_reg hW' hEn hK' (fun p h => hO.rg p (hOut _ hND p h)) hq).trans hreg1
        · have h1 : (st1.data.dmem.get? a).isSome := by
            rw [hsame a fun h => h.elim (hO.hdr a hxa) (hO.win a hxa)]
            exact hO.map a hxa
          exact hq.2.2.2.1 a h1)).mono fun _ ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
  | «at» i => simp [NAW.eLeaf] at hf
  | ret a => simp [NAW.eLeaf] at hf
  | out l => simp [NAW.eLeaf] at hf
  | stuck i => simp [NAW.eLeaf] at hf

/-- **Back from `dispatch`: the return**: `NPost`, the outputs `Out m` erased as at the entry. -/
theorem NAW.retStep {Out : MachineData → BitVec 64 → Prop} {Rel : MachineData → DataMem → Prop}
    (hp : Placed N.code k) (hx : ExtFs) (hF : N.Facts cb task) (hW : MCWin N.fsz c m)
    (hO : NAOut N.fsz c cb N.cp m (Out m))
    (hLoc : ∀ d d' : DataMem, (∀ p, Out m p → d'.get? p = d.get? p) → Rel m d → Rel m d')
    {J : List (BitVec 64 × Nat)} (hJ : J1 (eraseM m (Out m)) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (eraseM m (Out m)) N.fsz (allocO m N.fsz c ++ J) N.cD (NAW.InvN N (Out m) (Rel m) m) g st) :
    Eventually (stepX) (fun st' => st'.pc = X86.retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      NPost N.cap N.ptr N.fsz c Out Rel m st'.data) st := by
  have hW' : MCWin N.fsz c (eraseM m (Out m)) :=
    hW.erase (fun a ha hxa => hO.win a hxa ha) (fun a ha hxa => hO.hdr a hxa ha)
  have hXr := xr_of hW hO
  obtain ⟨h18, hcap, hptr, hrel, hlive, hxm⟩ := hA.p
  have hr0 : N.cD.rs[0]? = some (17, N.fsz + 8) := by rw [hF.rsD]; rfl
  have hr1 : N.cD.rs[1]? = some (5, 24) := by rw [hF.rsD]; rfl
  refine At2H.walkAll hx hp hA hF.wD fun ⟨cs, S', s⟩ hf st1 hl _ => ?_
  cases s with
  | ret a =>
    simp only [NAW.rLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf
    obtain ⟨hok, hlim, hS1, hl0, hl8, hl16⟩ := hf
    refine leafRetW hA (ws := [1]) hok (fun st' hm _ h1 h2 h3 h4 => ⟨?_, h2, ?_⟩) st1 hl
    · rw [h1]
      exact retOf_erase hXr
    · have hH : N.cD.H k g st.data = [] := by simp [Cut2H.H, heapOf, hF.hpD]
      have hlv : live st'.data.dmem = live st.data.dmem := leafReg hW' hA hr0 hr1 hlim hm
      have hP : ptrOf m st'.data.dmem = ptrOf m st.data.dmem := hdrKeep hA hr1 hm hS1 (o := 8) (by omega) hl8
      have hsm := hm.sameOutside_within hA.wf (writesWithin_limOf S')
      have hxk : ∀ a, Out m a → (st'.data.dmem.get? a).isSome := fun a hxa =>
        hm.kept hA.wf a (hxm a hxa)
      refine ⟨?_, hP.trans hptr, ?_, hLoc _ _ (fun p hp => hsm p fun h =>
        (inLim_mc hA hW'.win hr0 hr1 hlim h).elim (hO.win p hp) (hO.hdr p hp)) hrel, hlv.trans hlive, ?_, ?_⟩
      · have h0 : word st'.data.dmem (outOf m + BitVec.ofNat 64 0) = word st.data.dmem (outOf m + BitVec.ofNat 64 0) :=
          hdrKeep hA hr1 hm hS1 (o := 0) (by omega) hl0
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
        exact h0.trans hcap
      · have h0 : word st'.data.dmem (outOf m + BitVec.ofNat 64 16) = _ := hdrWord hA hr1 hm hS1 (o := 16) (by omega)
        rw [linEq_eval _ hl16, ev_var, vars_envAt, h18] at h0
        exact h0
      · refine (erase_frame (h4.mono fun a h => mc_frame hW' hJ hr1 hA.fixed (by rwa [hH] at h))).mono
          fun a h => ?_
        rcases h with h | hxa
        · rcases h with h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · by_cases hxa : Out m a
            · exact .inr (.inr (.inr (.inr hxa)))
            · rw [eraseM_out hxa] at h
              exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr hxa)))
      · refine ⟨h3.1, fun a ha => ?_, h3.2.2⟩
        by_cases hxa : Out m a
        · exact hxk a hxa
        · exact h3.2.1 a (by rw [eraseM_out hxa]; exact ha)
  | «at» i => simp [NAW.rLeaf] at hf
  | call l i => simp [NAW.rLeaf] at hf
  | out l => simp [NAW.rLeaf] at hf
  | stuck i => simp [NAW.rLeaf] at hf

/-- **A no-allocation wrapper's contract**: from its decided code facts, `dispatch`'s contract (`DispSpecX D Xe`) and
what the caller knows of the family `F m` at `dispatch`'s entry (`ND`): `PreF`, the entry condition, the outputs inside
`Out m`, the result `Rel` (about `Out m`'s bytes only: `hLoc`). -/
theorem NAW.spec {Out : MachineData → BitVec 64 → Prop} {Rel : MachineData → DataMem → Prop}
    {F : MachineData → Family} {Xe : Family → MachineData → Prop} {Pw : MachineData → Prop}
    {rl : MachineData → List (BitVec 64 × Nat)} (hp : Placed N.code k) (hx : ExtFs) (hok : N.ok cb task = true)
    (hd : DispSpecX D Xe) (hP : ∀ m, Pw m → NAPre N cb task (rl m) (D + S) m)
    (hO : ∀ m, Pw m → NAOut N.fsz (D + S) cb N.cp m (Out m)) (hS : ∀ m, (F m).S = S)
    (hPre : ∀ m, Pw m → ∀ d, ND N cb task (D + S) m d → PreF D (F m) d)
    (hXe : ∀ m, Pw m → ∀ d, ND N cb task (D + S) m d → Xe (F m) d)
    (hOut : ∀ m, Pw m → ∀ d, ND N cb task (D + S) m d → ∀ p, (F m).out d 0 (nOf d) p → Out m p)
    (hRel : ∀ m, Pw m → ∀ d d', ND N cb task (D + S) m d → DispatchKit.Post D (F m) d d' → Rel m d'.dmem)
    (hLoc : ∀ m, Pw m → ∀ d d' : DataMem, (∀ p, Out m p → d'.get? p = d.get? p) → Rel m d → Rel m d') :
    Spec (Host.addrOf k) Pw (NPost N.cap N.ptr N.fsz (D + S) Out Rel) :=
  fun m hw => (NAW.entry (X := Out m) (Rel := Rel m) hp hx (NAW.facts hok) (hP m hw) (hO m hw) hd (hS m)
    (hPre m hw) (hXe m hw) (hOut m hw) (hRel m hw)).bind fun _ ⟨_, hJ, _, hA⟩ =>
    NAW.retStep hp hx (NAW.facts hok) (hP m hw).w (hO m hw) (hLoc m hw) hJ hA

open X86.End (numThreadsAddr inTaskAddr) in
/-- **The facts a no-allocation wrapper's caller gives, on one thread**: for every entry `m` of `Pw`, `NAPre` (the
window, the read-only ranges), the outputs `Out m`, the family's stack, the ambient state over the window, the statics
apart from the header, `IN_TASK` outside the inputs and outputs, and at `dispatch`'s entry `d` (`ND`): the
precondition's caller part, the outputs inside `Out m`, the result `Rel` (about `Out m`'s bytes only). -/
structure NAFam [XHostV] [AllocModel] (N : NAW) (cb : Nat) (task : Label) (D S : Nat)
    (Out : MachineData → BitVec 64 → Prop) (Rel : MachineData → DataMem → Prop) (F : MachineData → Family)
    (Pw : MachineData → Prop) (rl : MachineData → List (BitVec 64 × Nat)) : Prop where
  pre : ∀ m, Pw m → NAPre N cb task (rl m) (D + S) m
  out : ∀ m, Pw m → NAOut N.fsz (D + S) cb N.cp m (Out m)
  stk : ∀ m, (F m).S = S
  amb : ∀ m, Pw m → Amb (stack + (D + S) + N.fsz) m
  no : ∀ m, Pw m → Apart numThreadsAddr 8 (outOf m) 24
  io : ∀ m, Pw m → ¬ InRange (outOf m) 24 (inTaskAddr m)
  it : ∀ m, Pw m → ∀ d, ND N cb task (D + S) m d →
    ¬ (F m).ro d (inTaskAddr d) ∧ ¬ (F m).out d 0 (nOf d) (inTaskAddr d)
  prf : ∀ m, Pw m → ∀ d, ND N cb task (D + S) m d → PreF D (F m) d
  ins : ∀ m, Pw m → ∀ d, ND N cb task (D + S) m d → ∀ p, (F m).out d 0 (nOf d) p → Out m p
  rel : ∀ m, Pw m → ∀ d d', ND N cb task (D + S) m d → DispatchKit.Post D (F m) d d' → Rel m d'.dmem
  loc : ∀ m, Pw m → ∀ d d' : DataMem, (∀ p, Out m p → d'.get? p = d.get? p) → Rel m d → Rel m d'

/-- **On one thread**: `dispatch`'s single-thread contract, the caller's facts `NAFam`. -/
theorem NAW.specI {Out : MachineData → BitVec 64 → Prop} {Rel : MachineData → DataMem → Prop}
    {F : MachineData → Family} {Pw : MachineData → Prop} {rl : MachineData → List (BitVec 64 × Nat)}
    (hp : Placed N.code k) (hx : ExtFs) (hok : N.ok cb task = true) (hd : DispatchSpecI D)
    (hF : NAFam N cb task D S Out Rel F Pw rl) :
    Spec (Host.addrOf k) Pw (NPost N.cap N.ptr N.fsz (D + S) Out Rel) :=
  NAW.spec hp hx hok (DispSpecX.ofI hd) hF.pre hF.out hF.stk hF.prf (fun m h d hnd => inline_of_amb (hF.pre m h).w
    (hF.amb m h) (hF.no m h) (hF.io m h) hnd.dispEntry (by rw [hF.stk m]; omega) (hF.it m h d hnd).1
    (hF.it m h d hnd).2) hF.ins hF.rel hF.loc

end

end

end X86.Auto
