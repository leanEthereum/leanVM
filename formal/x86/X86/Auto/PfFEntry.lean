module

public import X86.Auto.PfFDefs
public import X86.Auto.PfFCalls
public import X86.Auto.AlignJ

/-!
# `Keccak256_path_fold_ec9af614`: the entry

The cuts run over `E0 hs m`, the entry with the hints' header and cells erased (`XH`: `Hints::push` moves and frees
them), with the outer ranges `allocO m 232 cW ++ J` (the callees' window below the frame, the registry, one-byte
ranges). `sepE`: the entry's regions (the frame, the leaf's block, the output, the closure) and heap ranges (the
path, the seed, `idx`, `c`) from the precondition's views, the window, the header, the hints' cells and the
read-only cells beside them. `entryA`: the entry cut over `m`; `entryX`: over the erased entry.
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.PfFC (cE)

@[expose] public section

/-- The callees' window below the frame, without the allocator's. -/
abbrev cW : Nat := 1080

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The erased bytes: the hints' header and cells at the entry. -/
def XH (hs : List Strm) (m : MachineData) (a : BitVec 64) : Prop := In (hOf m, 24) a ∨ InHints m.dmem (hOf m) hs a

/-- The entry with the hints erased. -/
noncomputable abbrev E0 (hs : List Strm) (m : MachineData) : MachineData := eraseM m (XH hs m)

/-- The heap ranges at the entry: the path, the seed, `idx`, `c`. -/
def heapE (m : MachineData) : List Rng := [(pathOf m, 160), (pkP m, 16), (idxP m, 8), (cP m, 8)]

/-- The cells beside the entry's: the window, the hints' header and cells, the read-only cells. -/
def roE (hs : List Strm) (m : MachineData) : List Rng :=
  [(W FR m, stack + cW), (hOf m, 24)] ++ hintsCells m.dmem (hOf m) hs ++ ro m

/-- The precondition's first owned cells, the stack cut at the frame. -/
def L10 (m : MachineData) : List Rng :=
  [(W FR m, stack + cW), (rspOf m - BitVec.ofNat 64 232, 240), (curOf m, 16), (outOf m, 16), (hOf m, 24),
    (envOf m, 24), (pathOf m, 160), (pkP m, 16), (idxP m, 8), (cP m, 8)]

omit [AllocModel] in
theorem entryCells_eq : entryCells m 232 [(4, 16), (5, 16), (9, 24)] =
    [(rspOf m - BitVec.ofNat 64 232, 240), (curOf m, 16), (outOf m, 16), (envOf m, 24)] := rfl

omit [XHostV] in
theorem fb_eq (h : stack + FR ≤ (rspOf m).toNat) :
    W FR m + BitVec.ofNat 64 (stack + cW) = rspOf m - BitVec.ofNat 64 232 := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := h
  unfold W
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below_add h (by show stack + 1080 ≤ stack + 1312; omega), toNat_below (by omega_only [h'])]
  show (rspOf m).toNat - (stack + 1312) + (stack + 1080) = (rspOf m).toNat - 232
  omega_only [h']

/-- **The entry's cells** from the precondition's views. -/
theorem sepE (hp : PreV hs m) :
    Sep m.dmem (entryCells m 232 [(4, 16), (5, 16), (9, 24)] ++ heapE m) (roE hs m) := by
  have hS := hp.hv.sep
  have e : own m ++ hintsCells m.dmem (hOf m) hs = [] ++ (W FR m, stack + FR + 8) :: ([(curOf m, 16),
      (outOf m, 16), (hOf m, 24), (envOf m, 24), (pathOf m, 160), (pkP m, 16), (idxP m, 8), (cP m, 8)] ++
      hintsCells m.dmem (hOf m) hs) := rfl
  rw [e] at hS
  have e1 : FR = 1312 := rfl
  have e2 : cW = 1080 := rfl
  have hc := Sep.cut (o := stack + cW) hS (by omega)
  rw [fb_eq hp.sp, show stack + FR + 8 - (stack + cW) = 240 by omega] at hc
  simp only [List.nil_append, List.cons_append] at hc
  rw [entryCells_eq]
  refine hc.sub (I := [1, 2, 3, 5, 6, 7, 8, 9])
    (J := [0, 4] ++ (List.range (hintsCells m.dmem (hOf m) hs).length).map (L10 m).length.add ++
      (List.range (ro m).length).map (L10 m ++ hintsCells m.dmem (hOf m) hs).length.add) (by decide) ?_ ?_ ?_
  · refine .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩
      (.cons ⟨_, rfl, wi_refl _⟩
      (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩
      (.cons ⟨_, rfl, wi_refl _⟩ .nil)))))))
  · refine All2.append (All2.append (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil))
      (All2.wInApp (all2_suffix (L10 m) _))) (all2_suffix (L10 m ++ hintsCells m.dmem (hOf m) hs) (ro m))
  · intro j hj hI
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hj hI
    rcases hj with ((rfl | rfl) | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩ <;> simp [L10] at hI <;> omega

omit [XHostV] in
theorem winBase_eq : winBase m 232 cW = W FR m := by
  unfold winBase W
  rfl

/-- A word of the closure at the entry. -/
theorem ev_env (hp : PreV hs m) {o : Nat} (ho : o + 8 ≤ 24) :
    (Sym.load 3 o 8).eval ((cE : Cut2H).envAt k (entryG m 232 []) m) = word m.dmem (envOf m + BitVec.ofNat 64 o) :=
  ev_load (b := m.regs.get64 .r9) rfl (hp.hv.sep.map (envOf m, 24) (by simp [own])) ho

theorem heapE_eq (hp : PreV hs m) : heapOf (cE : Cut2H).heap ((cE : Cut2H).envAt k (entryG m 232 []) m) = heapE m := by
  show [((Sym.var 2).eval _, ((Sym.lit 160).eval _).toNat), ((Sym.load 3 0 8).eval _, ((Sym.lit 16).eval _).toNat),
    ((Sym.load 3 8 8).eval _, ((Sym.lit 8).eval _).toNat), ((Sym.load 3 16 8).eval _, ((Sym.lit 8).eval _).toNat)] = _
  rw [ev_env hp (o := 0) (by decide), ev_env hp (o := 8) (by decide), ev_env hp (o := 16) (by decide),
    BitVec.add_zero]
  rfl

/-- **The entry cut** over `m`, its heap ranges the path, the seed, `idx` and `c`. -/
theorem entryA (hp : PreV hs m) :
    At2H k m 232 (allocO m 232 cW) cE (fun _ _ => True) (entryG m 232 []) ⟨m, Host.addrOf k⟩ := by
  have hS := sepE hp
  have hW : (W FR m, stack + cW) ∈ roE hs m := by simp [roE]
  have w0 : 0 < stack + cW := by show 0 < stack + 1080; omega
  refine At2H.entryH (rest := [(4, 16), (5, 16), (9, 24)]) hS (by simp) (heapE_eq hp) (fun c hc hc0 o ho => ?_)
    fun o ho => ?_
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winBase_eq]
      exact ((hS.ro c hc _ hW).apart hc0 w0)
    · exact hS.reg c (List.mem_append_left _ hc)
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [winBase_eq]
      exact hS.nw _ (List.mem_append_right _ hW)
    · exact base_nw

/-- The frame inside the stack cell. -/
theorem frame_wi (hp : PreV hs m) : Wi (rspOf m - BitVec.ofNat 64 232, 240) (W FR m, stack + FR + 8) := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hn := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
  unfold NoWrap at hn
  have e1 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have e2 : (rspOf m - BitVec.ofNat 64 232).toNat = (rspOf m).toNat - 232 := toNat_below (by omega_only [h'])
  show (W FR m).toNat ≤ (rspOf m - BitVec.ofNat 64 232).toNat ∧
    (rspOf m - BitVec.ofNat 64 232).toNat + 240 ≤ (W FR m).toNat + (stack + 1312 + 8)
  rw [e1, e2]
  omega_only [h']

/-- Each entry region and heap range inside an owned cell other than the hints' header. -/
theorem entry_sub (hp : PreV hs m) :
    ∀ c ∈ entryCells m 232 [(4, 16), (5, 16), (9, 24)] ++ heapE m,
      ∃ i c', (own m)[i]? = some c' ∧ i ≠ 3 ∧ Wi c c' := by
  intro c hc
  rw [entryCells_eq] at hc
  simp only [heapE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, _, rfl, by decide, frame_wi hp⟩
  · exact ⟨1, _, rfl, by decide, wi_refl _⟩
  · exact ⟨2, _, rfl, by decide, wi_refl _⟩
  · exact ⟨4, _, rfl, by decide, wi_refl _⟩
  · exact ⟨5, _, rfl, by decide, wi_refl _⟩
  · exact ⟨6, _, rfl, by decide, wi_refl _⟩
  · exact ⟨7, _, rfl, by decide, wi_refl _⟩
  · exact ⟨8, _, rfl, by decide, wi_refl _⟩

/-- **The entry cut over the erased entry**, the erased bytes outer. -/
theorem entryX (hp : PreV hs m) :
    At2H k (E0 hs m) 232 (allocO m 232 cW ++ xJ m (XH hs m)) cE (fun _ _ => True) (entryG m 232 [])
      ⟨m, Host.addrOf k⟩ := by
  have hA := entryA (k := k) hp
  have hV := hp.hv
  have hH : (own m)[3]? = some (hOf m, 24) := rfl
  have hout : ∀ c, (∃ i c', (own m)[i]? = some c' ∧ i ≠ 3 ∧ Wi c c') → ∀ a, In c a → ¬ XH hs m a :=
    fun c ⟨i, c', hc', hi, hw⟩ a ha => hV.outX hH (.inl ⟨i, hc', hi⟩)
      (in_wi hw (hV.sep.nw c' (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hc')))) ha)
  refine At2H.erase hA (fun r b n hb a ha => ?_) (fun i hi => ?_) (fun x hx a ha => ?_)
  · have hb' : (entryCells m 232 [(4, 16), (5, 16), (9, 24)])[r]? = some (b, n) := by
      rw [← entry_regions (k := k) (ret := (cE : Cut2H).ret)]
      exact hb
    exact hout _ (entry_sub hp _ (List.mem_append_left _ (List.mem_of_getElem? hb'))) a ha
  · have hn := hV.sep.nw (W FR m, stack + FR + 8) (by simp [own])
    have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
    unfold NoWrap at hn
    have e1 : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
    refine hout (rspOf m, 8) ⟨0, _, rfl, by decide, ?_⟩ _ (in_off _ hi)
    show (W FR m).toNat ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ (W FR m).toNat + (stack + 1312 + 8)
    rw [e1]
    omega_only [h']
  · have hx' : x ∈ heapE m := by
      have e : (cE : Cut2H).H k (entryG m 232 []) m = heapE m := heapE_eq hp
      rw [← e]
      exact hx
    exact hout _ (entry_sub hp _ (List.mem_append_right _ hx')) a ha

omit [XHostV] in
/-- The window below the frame inside the stack cell. -/
theorem win_wi : Wi (W FR m, stack + cW) (W FR m, stack + FR + 8) :=
  ⟨Nat.le_refl _, by show (W FR m).toNat + (stack + 1080) ≤ (W FR m).toNat + (stack + 1312 + 8); omega⟩

/-- **The callees' window over the erased entry.** -/
theorem allocWinE (hp : PreV hs m) : AllocWin (E0 hs m) 232 cW := by
  have hc := hp.hv.sep.cell (c := (W FR m, stack + FR + 8)) (by simp [own])
  have hw : AllocWin m 232 cW := by
    refine ⟨by show stack + 1080 + 232 ≤ (rspOf m).toNat; have := hp.sp; omega, ?_, ?_, ?_, hp.df⟩ <;>
      rw [winBase_eq]
    · exact hc.1.mono (by show stack + 1080 ≤ stack + 1312 + 8; omega)
    · exact hc.2.1
    · exact hc.2.2
  refine AllocWin.erase hw fun a ha => hp.hv.outX (iH := 3) rfl (.inl ⟨0, rfl, by decide⟩) ?_
  rw [winBase_eq] at ha
  have hn := hc.2.1
  exact in_wi win_wi hn ha

end

end

end X86.Auto.PfF
