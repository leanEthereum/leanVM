module

public import X86.Auto.SiteAlloc
public import X86.Auto.ViewCall
public import X86.Auto.Align
public import X86.Pilot.Memset

/-!
# `memset` sites

`At2H.memsetG`: `memset(dst, c, n)` from the frame's base, `dst` at offset `o1` of a region `r` of the cut (not the
frame: an element region carved from a heap range, a caller's region), `n` a literal; any outer ranges. The
precondition comes from the cut (the region and the window, `40 ≤ stack + c`); the continuation gets the bytes set,
the effect as `Eff` over the destination and the stack cell `winCell`, the registry unchanged. The decidable side
conditions (`memsetOk`, `B.i`) are auto-params.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

/-- Bytes set to `v`, mapped: each is `some v`. -/
theorem bytes_get {d : DataMem} {a : BitVec 64} {n : Nat} {v : UInt8} (hb : bytesOf d a n = List.replicate n v)
    (hm : Mapped d a n) : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some v := by
  intro i hi
  have h1 := congrArg (fun l => l[i]?) hb
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, List.getElem?_replicate, hi, ite_true,
    Option.map_some] at h1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [hy] at h1 ⊢
  simp only [Option.getD_some, Option.some.injEq] at h1
  rw [h1]

/-- A window bound from the function's own window size. -/
theorem le_stack [AllocModel] {a c : Nat} (h : a ≤ c) : a ≤ stack + c := Nat.le_trans h (Nat.le_add_left c stack)

/-- A `memset` call from the frame's base, `n` bytes at offset `o1` of region `r` (not the frame), inside it. -/
def memsetOk (fsz : Nat) (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) (r o1 n : Nat) : Bool :=
  callOkL fsz A B S clim && frameCall A.toCut S fsz && S.reg .rdx == some (.lit n) && clim.contains (r, o1, o1 + n) &&
    r != 0 && decide (0 < n ∧ n < 2 ^ 64) && (A.rs[r]?.map fun p => decide (o1 + n ≤ p.2)).getD false

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz c : Nat} {J : List (BitVec 64 × Nat)}
  {A B : Cut2H} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

/-- **`memset(dst, c, n)`**: see the file header. `hdi`: RDI at the call is offset `o1` of region `r`. -/
theorem At2H.memsetG (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hmem : Spec (Labels.label "memset") Memset.Pre Memset.Post) {i : Nat} {cs : List (SBool × Bool)}
    (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call "memset" i⟩ st1) {clim : List (Nat × Nat × Nat)}
    {r o1 n : Nat} (hdi : reg st1.data .rdi = (A.envAt k g st.data).base r + BitVec.ofNat 64 o1)
    (hal : (rspOf m0 - BitVec.ofNat 64 fsz).toNat % 16 = 8)
    (hB : ∀ st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Memset.Post st1.data st2.data →
      (∀ j < n, st2.data.dmem.get? ((A.envAt k g st.data).base r + BitVec.ofNat 64 (o1 + j)) =
        some (Memset.byte st1.data)) →
      Eff st1.data.dmem st2.data.dmem [((A.envAt k g st.data).base r + BitVec.ofNat 64 o1, n), winCell m0 fsz c] →
      (∀ q, live st2.data.dmem q = live st1.data.dmem q) →
      P' (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data)
    (hK : 40 ≤ stack + c := by first | omega | exact le_stack (by decide))
    (hok : memsetOk fsz A B S clim r o1 n = true := by decide +kernel)
    (hi : B.i = i := by rfl) :
    Eventually (stepX) (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
      (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [memsetOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem, bne_iff_ne,
    ne_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hcall, hfc⟩, hdx⟩, hcl⟩, hr0⟩, hn0, hn64⟩, hsz⟩ := hok
  cases hrs : A.rs[r]? with
  | none => rw [hrs] at hsz; cases hsz
  | some p =>
  obtain ⟨j, sz⟩ := p
  rw [hrs] at hsz
  simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at hsz
  have hm := hl.1
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrs]
    rfl
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at hfc
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hfc.1]
    rfl
  rw [Env.base_eq hb] at hdi hB
  obtain ⟨hK0, hZm, hZn, -, hZo⟩ := At2H.winJ hA hw hm hfc (K := 40) hK
  have hrsp := hA.rsp_call hm hfc
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := hA.fixed.base_eq
  have hnwr := hA.wf.noWrap r (g j) sz hb
  have hdis := hA.wf.disjoint r 0 _ _ _ _ hr0 hb hb0
  have hapW : Apart (g j) sz (winBase m0 fsz c) (stack + c) :=
    hA.outer r (g j) sz hb _ (List.mem_append_left _ (List.mem_cons_self ..))
  have hapG : Apart (g j) sz base size := hA.outer r (g j) sz hb _ (List.mem_append_left _ (reg_memO m0 fsz c))
  have hgn := hw.g
  have hwn := hw.nw
  unfold Apart at hapW hapG hgn
  unfold NoWrap at hwn
  rw [h17, hF] at hdis
  have hn : (reg st1.data .rdx).toNat = n := by
    rw [reg, hm.regs .rdx _ hdx, ev_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hdn : (g j + BitVec.ofNat 64 o1).toNat = (g j).toNat + o1 := toNat_add_ofNat _ _ (by omega)
  have hzn : (rspOf st1.data - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - fsz - 40 := by
    rw [toNat_below hK0, hrsp, hF]
  have hk1 := hm.kept hA.wf
  have hmr : Mapped st1.data.dmem (g j) sz :=
    (show Mapped st.data.dmem (g j) sz from hA.wf.mapped r _ _ hb).of_kept hk1
  simp only [callOkL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcall
  obtain ⟨⟨⟨hcall, -⟩, hhl⟩, hal'⟩ := hcall
  have hdz : Apart (g j + BitVec.ofNat 64 o1) n (rspOf st1.data - BitVec.ofNat 64 40) 48 := by
    unfold Apart
    rw [hdn, hzn]
    omega
  have hPre : Memset.Pre st1.data := by
    refine ⟨?_, ?_, hZm, hZn, ?_, by rw [hrsp]; exact hal, (hm.df.trans hA.df).trans hw.df⟩
    · show Mapped _ (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hn]
      exact mapped_sub hmr hnwr (by omega) (by omega)
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hdi, hn]
      unfold NoWrap
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data - BitVec.ofNat 64 40) 48
      rw [hdi, hn]
      exact hdz
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hl.2.2 hmem hPre hi hcall fun st2 hq => ?_
  have hq' := hq
  obtain ⟨hbytes, -, hsame, hsav⟩ := hq'
  have hsame' : SameOutside st1.data.dmem st2.data.dmem fun a =>
      In (g j + BitVec.ofNat 64 o1, n) a ∨ InRange (rspOf st1.data - BitVec.ofNat 64 40) 40 a := by
    have h := hsame
    simp only [Memset.dst, Memset.zone, Memset.len, hdi, hn] at h
    exact h
  have hz40 : ∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 40) 40 a → InC [winCell m0 fsz c] a :=
    winCell_in hw (o := 0) (by rw [hrsp, BitVec.add_zero]) (Nat.zero_le _) hK
  refine ⟨?_, aliases_var hal' _ _ _, hB st2 hm hq (fun i hi => ?_) ⟨hsame'.mono fun a h => ?_, hsav.2.1⟩
    (fun q => ?_)⟩
  · rw [List.drop_eq_nil_of_le hhl]
    refine CallEffH.nil (hsame'.mono fun a h => ?_) hsav
    rcases h with h | h
    · exact .inl (At2H.inLimR hA hrs hcl hsz (by rwa [Nat.add_sub_cancel_left]))
    · obtain ⟨o, ho, h⟩ := hZo a h
      exact .inr ⟨o, List.mem_append_left _ ho, h⟩
  · have hb2 := bytes_get (v := Memset.byte st1.data) (by
      have h := hbytes
      simp only [Memset.dst, Memset.len, hdi, hn] at h
      exact h) ((mapped_sub hmr hnwr (by omega) (by omega)).of_kept hsav.2.1) i hi
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hb2
  · rcases h with h | h
    · exact .inl ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, h⟩ := hz40 a h
      exact .inl ⟨x, List.mem_cons_of_mem _ hx, h⟩
  · rw [live_congr fun i hi => hsame' _ fun h => ?_]
    have hbn := base_nw
    unfold NoWrap at hbn
    have hx : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · have h' := (inRange_iff (show NoWrap (g j + BitVec.ofNat 64 o1) n by unfold NoWrap; omega)).mp h
      rw [hdn, hx] at h'
      omega
    · have h' := (inRange_iff (show NoWrap (rspOf st1.data - BitVec.ofNat 64 40) 40 by unfold NoWrap; omega)).mp h
      rw [hzn, hx] at h'
      omega

end

end

end X86.Auto.V
