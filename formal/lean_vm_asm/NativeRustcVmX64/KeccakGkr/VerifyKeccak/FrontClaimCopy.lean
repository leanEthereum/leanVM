module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontClaimCall
public import NativeRustcVmX64.Code.Vm.Memcpy.Names

/-! The four `memcpy` calls preserve the other frame and scratch slices. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame NativeRustcVmX64.Vm.VerifyKeccak
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Layout (Same WordAt.of_same BytesAt.of_same EWAt.of_same BufEWAt.of_same)
open NativeRustcVm.Transcript (off off_add off_zero tstateBytes)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt weightsOff weightsBytes scratchBytes claimBytes)
open NativeVm.Model

@[expose] public section

inductive CopySlice where
  | frame (offset size : Nat)
  | scratch (offset size : Nat)

def CopySlice.region (m : MachineData) : CopySlice → Region
  | .frame j n => localSlice m j n
  | .scratch j n => scratchSlice m j n

def CopySlice.fits : CopySlice → Prop
  | .frame j n => j < 2544 ∧ j + n ≤ 2544
  | .scratch j n => j < scratchBytes ∧ j + n ≤ scratchBytes

def CopySlice.apart : CopySlice → CopySlice → Prop
  | .frame j n, .frame i k | .scratch j n, .scratch i k => j + n ≤ i ∨ i + k ≤ j
  | _, _ => True

abbrev CopyChange (m d d' : MachineData) (rs : List CopySlice) :=
  NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InAny (rs.map (CopySlice.region m)))

end

public section

variable [Host] {m d d' : MachineData} {k : Nat} {a : Region} {s tr : TState}
  {inst values : Array EW} {inputs : Array EW × EW}

instance (r : CopySlice) : Decidable r.fits := by cases r <;> unfold CopySlice.fits <;> infer_instance
instance (r t : CopySlice) : Decidable (r.apart t) := by cases r <;> cases t <;> unfold CopySlice.apart <;> infer_instance

private theorem slice_parent (hp : VerifyKeccakPre a s inst values m) (r : CopySlice) (h : r.fits) :
    ∃ p ∈ outerStack m :: frontWrites m ++ outerReads m a inst values, Within (r.region m) p := by
  cases r with
  | frame j n => exact ⟨_, by simp, localWithin hp.1 (by have := h.1; change j < 2600; omega)
      (by have := h.2; change j + n ≤ 2600; omega)⟩
  | scratch j n => exact ⟨scratchRegion m, by simp [frontWrites, keccakWrites], scratchWithin hp h.1 h.2⟩

private theorem slice_ok (g : CallGeometry (s := s) m d a inst values 0 48) (r : CopySlice) (h : r.fits) :
    (r.region m).Ok d.dmem := by
  obtain ⟨p, hp, hh⟩ := slice_parent g.outer r h
  exact within_ok hh (g.parentOk hp)

omit [Host] in
private theorem slice_nw [Labels] (hp : VerifyKeccakPre a s inst values m) (r : CopySlice) (h : r.fits) :
    NativeRustcVm.NoWrap (r.region m).addr (r.region m).size := by
  cases r with
  | frame j n => exact (localNw hp.1).sub (o := j) (m := n) (by have := h.2; change j + n ≤ 2600; omega)
  | scratch j n =>
    exact ((Areas.ok (outer_areas hp) (r := scratchRegion m)
      (List.mem_append_left _ (by simp [frontWrites, keccakWrites]))).2).sub h.2

omit [Host] in
private theorem slices_apart [Labels] (hp : VerifyKeccakPre a s inst values m)
    (r t : CopySlice) (hr : r.fits) (ht : t.fits) (h : r.apart t) :
    NativeRustcVm.Apart (r.region m).addr (r.region m).size (t.region m).addr (t.region m).size := by
  cases r with
  | frame j n =>
    cases t with
    | frame i l =>
      exact localApart hp.1 (by have := hr.1; change j < 2600; omega)
        (by have := ht.1; change i < 2600; omega) h
    | scratch i l =>
      exact within_apart (within_self (localSlice m j n)) (scratchWithin hp ht.1 ht.2)
        (localOuterApart hp (by have := hr.1; change j < 2600; omega)
          (by have := hr.2; change j + n ≤ 2600; omega) (r := scratchRegion m)
          (by simp [frontWrites, keccakWrites]))
  | scratch j n =>
    cases t with
    | frame i l =>
      apply NativeRustcVm.Apart.symm
      exact within_apart (within_self (localSlice m i l)) (scratchWithin hp hr.1 hr.2)
        (localOuterApart hp (by have := ht.1; change i < 2600; omega)
          (by have := ht.2; change i + l ≤ 2600; omega) (r := scratchRegion m)
          (by simp [frontWrites, keccakWrites]))
    | scratch i l => exact scratchApart hp hr.1 ht.1 h

omit [Host] in
/-- A fitted slice disjoint from the changes keeps its memory representation. -/
theorem copySame [Labels] (hp : VerifyKeccakPre a s inst values m) {rs : List CopySlice}
    (h : CopyChange m d d' rs) (r : CopySlice) (hr : r.fits)
    (ha : ∀ t ∈ rs, t.fits ∧ r.apart t) : Same d.dmem d'.dmem (r.region m).addr (r.region m).size := by
  refine NativeRustcVm.Layout.Same.of_sameOutside h (fun j hj hq ↦ ?_)
  obtain ⟨t, ht, hq⟩ := hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact (slices_apart hp r w hr (ha w hw).1 (ha w hw).2).not_inRange_add
    (slice_nw hp r hr) (slice_nw hp w (ha w hw).1) hj hq

omit [Host] in
/-- The modeled change of a block consists of its concrete eight-byte stack writes. -/
private theorem blockChange [Labels] {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (hwf : (frontEnv m d rs ret).WF) (hm : Match (frontEnv m d rs ret) S d')
    {offs : List Nat}
    (hs : ∀ w ∈ S.mem, w.r = 0 ∧ w.n = 8 ∧ w.off ∈ offs ∧ w.off + 8 ≤ frameSize + 8) :
    CopyChange m d d' (offs.map fun i ↦ .frame i 8) := by
  intro q hq
  apply hm.get?_mem0 hwf
  intro hw
  obtain ⟨w, hw', b, sz, hb, j, hj, hj', eq⟩ := written_off hwf hw
  obtain ⟨h0, hn, ho, hle⟩ := hs w hw'
  rw [h0] at hb
  change some (frontBase m, 2600) = some (b, sz) at hb
  have hbase : frontBase m = b := congrArg Prod.fst (Option.some.inj hb)
  subst b
  apply hq
  simp only [List.map_map]
  refine ⟨localSlice m w.off 8, List.mem_map_of_mem ho, ?_⟩
  rw [eq, show j = w.off + (j - w.off) by omega, ← off_add]
  exact NativeRustcVm.inRange_add (by change j - w.off < 8; omega) (by change 8 ≤ 2 ^ 64; decide)

private theorem memcpyPre (g : CallGeometry (s := s) m d a inst values 0 48) {dst src : CopySlice} {n : Nat}
    (hD : dst.fits) (hS : src.fits) (hDS : dst.apart src)
    (hsp : NativeRustcVm.Apart (dst.region m).addr n (rspOf d) 8)
    (hd : reg d .rdi = (dst.region m).addr) (hs : reg d .rsi = (src.region m).addr)
    (hn : (reg d .rdx).toNat = n) (hdn : (dst.region m).size = n) (hsn : (src.region m).size = n) :
    MemcpyPre d := by
  have hdo := slice_ok g dst hD
  have hso := slice_ok g src hS
  have hap := slices_apart g.outer dst src hD hS hDS
  unfold MemcpyPre
  dsimp only
  rw [hd, hs, hn, ← hdn]
  obtain ⟨hsm, hsw⟩ := hso
  have he : (src.region m).size = (dst.region m).size := hsn.trans hdn.symm
  rw [he] at hsm hsw hap
  rw [← hdn] at hsp
  exact ⟨g.stack, hdo.1, hsm, hdo.2, hsw, hap, hsp⟩

private theorem copyStackApart (g : CallGeometry (s := s) m d a inst values 0 48) {dst : CopySlice}
    (hD : dst.fits) (hAbove : ∀ i n, dst = .frame i n → 56 ≤ i ∧ 0 < n) :
    NativeRustcVm.Apart (dst.region m).addr (dst.region m).size (rspOf d) 8 := by
  have hs : stackBelow d 0 = rspOf d := by simp [stackBelow]
  cases dst with
  | frame i n =>
    obtain ⟨hi, hn⟩ := hAbove i n rfl
    have hh := (g.localRegion hi (by have := hD.2; change i + n ≤ 2600; omega) hn).2
    rw [hs] at hh
    exact NativeRustcVm.Apart.symm hh
  | scratch i n =>
    have hh := within_apart (within_self (stackRegion d 0)) (scratchWithin g.outer hD.1 hD.2)
      (stackOuterApart g (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))
    change NativeRustcVm.Apart (stackBelow d 0) 8 _ _ at hh
    rw [hs] at hh
    exact NativeRustcVm.Apart.symm hh

/-- The return from `memcpy` changes only the destination and keeps the frame. -/
private theorem invokeCopy {E : Env} {st : MachineState} {next : Int64} {Q : MachineState → Prop}
    (mc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (g : CallGeometry (s := s) m st.data a inst values 0 48) (hc : PcOk E (.call "memcpy") next st)
    (dst src : CopySlice) (hD : dst.fits) (hS : src.fits) (hDS : dst.apart src)
    (hAbove : ∀ i n, dst = .frame i n → 56 ≤ i ∧ 0 < n)
    (hd : reg st.data .rdi = (dst.region m).addr) (hs : reg st.data .rsi = (src.region m).addr)
    (hn : (reg st.data .rdx).toNat = (dst.region m).size)
    (hlen : (src.region m).size = (dst.region m).size)
    (cont : ∀ d', FrontBody m bodyOff d' → Saved st.data d' → CopyChange m st.data d' [dst] →
      NativeRustcVm.BytesAt d'.dmem (dst.region m).addr
        (bytesOf st.data.dmem (src.region m).addr (src.region m).size) →
      Eventually (step1 Host.exe) Q ⟨d', next⟩) : Eventually (step1 Host.exe) Q st := by
  have pre := memcpyPre g hD hS hDS (copyStackApart g hD hAbove) hd hs hn rfl hlen
  refine call_then hc mc pre fun st' hp hr hpost ↦ ?_
  obtain ⟨d', pc⟩ := st'
  change pc = _ at hp
  subst pc
  unfold MemcpyPost at hpost
  dsimp only at hpost
  rw [hd, hs, hn, ← hlen] at hpost
  obtain ⟨-, hb, hm, hsv⟩ := hpost
  have hb' : FrontBody m bodyOff d' := frontCallBody g (by decide) (ws := [dst.region m]) (by
    intro r hr
    rw [List.mem_singleton] at hr
    subst r
    cases dst with
    | frame i n => exact .inl (localUnder g.outer.1 (by decide) hD.1 hD.2)
    | scratch i n => exact .inr ⟨scratchRegion m, by simp [frontWrites, keccakWrites], scratchWithin g.outer hD.1 hD.2⟩)
    (fun q hq ↦ hm q (fun h ↦ hq ⟨_, by simp, hlen ▸ h⟩)) hsv hr
  exact cont d' hb' hsv (fun q hq ↦ hm q (fun h ↦ hq ⟨_, by simp, hlen ▸ h⟩)) hb

private theorem copyBlock (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (mc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hf : FrontBody m bodyOff d) {j : Nat} {b : List Directive} {S T : SState}
    (hi : b.IsInfixAt code j) (hne : b ≠ []) (hx : exec b S = some (T, .call "memcpy"))
    {rs : List (BitVec 64 × Nat)} {E : Env}
    (he : E = frontEnv m d rs (Host.addrOf (k + (j + b.length))).toBitVec)
    (hwf : E.WF) (hm : Match E S d)
    (hmid : MidOk frameSize 48 frontSlots T = true) {offs : List Nat}
    (hwrite : ∀ w ∈ T.mem, w.r = 0 ∧ w.n = 8 ∧ w.off ∈ offs ∧ w.off + 8 ≤ frameSize)
    (dst src : CopySlice) (hD : dst.fits) (hS : src.fits) (hDS : dst.apart src)
    (hAbove : ∀ i n, dst = .frame i n → 56 ≤ i ∧ 0 < n)
    (hlen : (src.region m).size = (dst.region m).size)
    (hsrc : ∀ j ∈ offs, (CopySlice.frame j 8).fits ∧ src.apart (.frame j 8))
    (hdi : ∀ call, Match E T call → reg call .rdi = (dst.region m).addr)
    (hsi : ∀ call, Match E T call → reg call .rsi = (src.region m).addr)
    (hdx : ∀ call, Match E T call → (reg call .rdx).toNat = (dst.region m).size)
    {Q : MachineState → Prop}
    (cont : ∀ call d', Match E T call → Saved call d' → FrontBody m bodyOff d' →
      CopyChange m call d' [dst] →
      NativeRustcVm.Transcript.Keeps d.dmem d'.dmem →
      CopyChange m d d' (dst :: (offs.map fun i ↦ .frame i 8)) →
      NativeRustcVm.BytesAt d'.dmem (dst.region m).addr
        (bytesOf d.dmem (src.region m).addr (src.region m).size) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + (j + b.length))⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + j)⟩ := by
  subst E
  refine frontBlock hp hpre.1 hf hi hne hx hwf hm (fun _ _ ↦ rfl) hmid
    (fun w hw ↦ ⟨(hwrite w hw).1, by rw [(hwrite w hw).2.1]; exact (hwrite w hw).2.2.2⟩)
    fun st hc hm' hpc ↦ ?_
  have g : CallGeometry (s := s) m st.data a inst values 0 48 := geom hpre hc (by decide) (by decide)
  have hs₁ := blockChange hwf hm' (offs := offs) fun w hw ↦ by
    obtain ⟨h0, hn, ho, hb⟩ := hwrite w hw
    exact ⟨h0, hn, ho, by omega⟩
  have hSrc := copySame hpre hs₁ src hS (by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact hsrc i hi)
  refine invokeCopy mc g hpc dst src hD hS hDS hAbove (hdi _ hm') (hsi _ hm') (hdx _ hm') hlen
    fun df hf' hs hv hb ↦ ?_
  have hb' : bytesOf st.data.dmem (src.region m).addr (src.region m).size =
      bytesOf d.dmem (src.region m).addr (src.region m).size := by
    unfold NativeRustcX64.bytesOf
    apply List.map_congr_left
    intro i hi
    rw [hSrc i (List.mem_range.mp hi)]
  rw [hb'] at hb
  refine cont st.data df hm' hs hf' hv (kept_trans (hm'.kept hwf) hs.2) (fun q hq ↦ ?_) hb
  rw [hv q (fun ⟨r, hr, h⟩ ↦ by
    change r ∈ [dst.region m] at hr
    rcases List.mem_singleton.mp hr with rfl
    exact hq ⟨_, List.mem_cons_self, h⟩)]
  exact hs₁ q (fun ⟨r, hr, hq'⟩ ↦ hq ⟨r, List.mem_cons_of_mem _ hr, hq'⟩)

private theorem gotCopyWf (hpre : VerifyKeccakPre a s inst values m) (hf : FrontBody m bodyOff d)
    {ret : BitVec 64} : (frontEnv m d (argRest m ++ [(gotAddr "memcpy", 8)]) ret).WF := by
  let r := argsRegion m 3
  have hr : r ∈ outerReads m a inst values := by simp [r, outerReads]
  have hA := outer_areas hpre
  have hg := outer_got hpre
  have hg' := hg.1 "memcpy" (by simp)
  have hApart := apart_frame hg'.2.2.1 hpre.1.1 frame_le
  have hArg := within_apart (frameWithin hpre.1) (within_self r) (Areas.stack_read hA hr)
  have hGotArg := hg'.2.2.2 _ (List.mem_map_of_mem (List.mem_append_right _ hr))
  apply fr_wf hf hpre.1 frame_le
  · intro p hp
    simp only [argRest, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Areas.ok hA (List.mem_append_right _ hr)
    · exact ⟨hg.mapped (by simp), hg'.2.1⟩
  · refine .cons (fun p hp ↦ ?_) (.cons (fun p hp ↦ ?_) (.cons (by simp) .nil))
    · simp only [argRest, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hArg
      · exact NativeRustcVm.Apart.symm hApart
    · rcases List.mem_singleton.mp hp with rfl
      exact NativeRustcVm.Apart.symm hGotArg

private theorem gotCopyMatch (hpre : VerifyKeccakPre a s inst values m) (hf : FrontBody m bodyOff d)
    {ret : BitVec 64} : Match (frontEnv m d (argRest m ++ [(gotAddr "memcpy", 8)]) ret) gotS d := by
  have hm : Match (frontEnv m d (argRest m) ret) argsS d := frontMatchArgs hf
  have g : CallGeometry (s := s) m d a inst values 0 bodyOff := geom hpre hf (by decide) (by decide)
  have hg := g.got [] (by simp)
  apply Match.withKnownBytes
  · refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.fr.rsp_eval, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, by simp [Sym.eval, Env.base, argRest, gotAddr], trivial⟩
    · exact hm.aliases (.ptr 0 2600) 1 0 rfl
    · exact hm.aliases (.ptr 0 2608) 1 8 rfl
    · exact hm.aliases (.ptr 0 2616) 1 16 rfl
  · intro i hi
    simpa [Sym.eval, Env.base, frameEnv, argRest] using hg.byte (l := "memcpy") (by simp) hi

private theorem copyMatch (hf : FrontBody m bodyOff d) (h13 : reg d .r13 = (Labels.label "memcpy").toBitVec)
    {ret : BitVec 64} : Match (frontEnv m d [] ret) copyS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.fr.rsp_eval, h13, trivial⟩ trivial trivial trivial

private theorem copyMatchArgs (hf : FrontBody m bodyOff d) (h13 : reg d .r13 = (Labels.label "memcpy").toBitVec)
    {ret : BitVec 64} : Match (frontEnv m d (argRest m) ret) copyArgsS d := by
  have hm : Match (frontEnv m d (argRest m) ret) argsS d := frontMatchArgs hf
  exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.fr.rsp_eval, h13, trivial⟩ trivial trivial
    ⟨hm.aliases (.ptr 0 2600) 1 0 rfl, hm.aliases (.ptr 0 2608) 1 8 rfl, hm.aliases (.ptr 0 2616) 1 16 rfl, trivial⟩

omit [Host] in
private theorem chain {d'' : MachineData} {rs ts : List CopySlice}
    (h : CopyChange m d d' rs) (h' : CopyChange m d' d'' ts) :
    CopyChange m d d'' (rs ++ ts) := fun q hq ↦
  (h' q (fun ⟨r, hr, hq'⟩ ↦ hq ⟨r, by rw [List.map_append]; exact List.mem_append_right _ hr, hq'⟩)).trans
    (h q (fun ⟨r, hr, hq'⟩ ↦ hq ⟨r, by rw [List.map_append]; exact List.mem_append_left _ hr, hq'⟩))

omit [Host] in
private theorem copyCoreKeep [Labels] (hp : VerifyKeccakPre a s inst values m)
    {rs : List CopySlice} (h : CopyChange m d d' rs)
    (hk : NativeRustcVm.Transcript.Keeps d.dmem d'.dmem) (hc : CopyCore m a tr inputs d)
    (hfit : ∀ r ∈ rs, r.fits ∧ (.frame 64 8 : CopySlice).apart r ∧ (.frame 80 8 : CopySlice).apart r ∧
      (.frame 96 8 : CopySlice).apart r ∧ (.scratch 143104 336 : CopySlice).apart r) :
    CopyCore m a tr inputs d' := by
  have localKeep : ∀ i ∈ [64, 80, 96], Same d.dmem d'.dmem (off (frontBase m) i) 8 := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact copySame hp h (.frame 64 8) (by decide) (fun r hr ↦ ⟨(hfit r hr).1, (hfit r hr).2.1⟩)
    · exact copySame hp h (.frame 80 8) (by decide) (fun r hr ↦ ⟨(hfit r hr).1, (hfit r hr).2.2.1⟩)
    · exact copySame hp h (.frame 96 8) (by decide) (fun r hr ↦ ⟨(hfit r hr).1, (hfit r hr).2.2.2.1⟩)
  have hA := outer_areas hp
  have hsep : NativeRustcVm.Apart (tstateRegion m).addr (tstateRegion m).size (scratchRegion m).addr scratchBytes :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hA.2.1).2).1 _ (by simp)
  have outerKeep (p : Region) (hr : p ∈ [tstateRegion m, a]) :
      Same d.dmem d'.dmem p.addr p.size := by
    have hr' : p ∈ frontWrites m ++ outerReads m a inst values := by
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [frontWrites, keccakWrites]
      · rcases List.mem_singleton.mp hr with rfl
        simp [outerReads]
    refine NativeRustcVm.Layout.Same.of_sameOutside h (fun j hj hq ↦ ?_)
    obtain ⟨r, hw, hq⟩ := hq
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
    have hW := (hfit w hw').1
    suffices hd : NativeRustcVm.Apart p.addr p.size (w.region m).addr (w.region m).size from
      hd.not_inRange_add (Areas.ok hA hr').2 (slice_nw hp w hW) hj hq
    cases w with
    | frame i n =>
      apply NativeRustcVm.Apart.symm
      exact localOuterApart hp (by have := hW.1; change i < 2600; omega)
        (by have := hW.2; change i + n ≤ 2600; omega) hr'
    | scratch i n =>
      rcases List.mem_cons.mp hr with rfl | hr
      · exact within_apart (within_self (tstateRegion m)) (scratchWithin hp hW.1 hW.2) hsep
      · rcases List.mem_singleton.mp hr with rfl
        exact NativeRustcVm.Apart.symm (scratchReadApart hp hW.1 hW.2 (by simp [outerReads]))
  exact hc.keep hk localKeep
    (copySame hp h (.scratch 143104 336) (by decide) (fun r hr ↦ ⟨(hfit r hr).1, (hfit r hr).2.2.2.2⟩))
    (outerKeep (tstateRegion m) (by simp)) (outerKeep a (by simp))

omit [Host] in
private theorem claimTransport {p q : BitVec 64} {c : KeccakClaimW}
    (h : ClaimAt d.dmem p c)
    (f : ∀ i (bs : List UInt8), i + bs.length ≤ claimBytes →
      NativeRustcVm.BytesAt d.dmem (off p i) bs → NativeRustcVm.BytesAt d'.dmem (off q i) bs) :
    ClaimAt d'.dmem q c := by
  obtain ⟨hv, ⟨hm, hml, hms⟩, ⟨hp, hpl, hps⟩⟩ := h
  refine ⟨?_, ⟨hm, ?_, ?_⟩, ⟨hp, ?_, ?_⟩⟩
  · unfold NativeRustcVm.EWAt at hv ⊢
    have hh := f 0 (NativeRustcVm.ewBytes c.value) (by rw [NativeRustcVm.length_ewBytes]; decide)
      (by simpa only [off_zero] using hv)
    simpa only [off_zero] using hh
  · exact f 16 _ (by rw [NativeRustcVm.length_wordBytes]; decide) hml
  · change NativeRustcVm.EWsAt _ (off q 16 + 8#64) _
    rw [show off q 16 + 8#64 = off q 24 from off_add q 16 8]
    have hn : 24 + (c.mu.toList.flatMap NativeRustcVm.ewBytes).length ≤ claimBytes := by
      rw [NativeRustcVm.length_ewsBytes]; change c.mu.toList.length ≤ 16 at hm; change _ ≤ 768; omega
    change NativeRustcVm.EWsAt d.dmem (off p 16 + 8#64) c.mu.toList at hms
    rw [show off p 16 + 8#64 = off p 24 from off_add p 16 8] at hms
    exact f 24 _ hn hms
  · exact f 280 _ (by rw [NativeRustcVm.length_wordBytes]; decide) hpl
  · change NativeRustcVm.EWsAt _ (off q 280 + 8#64) _
    rw [show off q 280 + 8#64 = off q 288 from off_add q 280 8]
    have hn : 288 + (c.point.toList.flatMap NativeRustcVm.ewBytes).length ≤ claimBytes := by
      rw [NativeRustcVm.length_ewsBytes]; change c.point.toList.length ≤ 30 at hp; change _ ≤ 768; omega
    change NativeRustcVm.EWsAt d.dmem (off p 280 + 8#64) c.point.toList at hps
    rw [show off p 280 + 8#64 = off p 288 from off_add p 280 8] at hps
    exact f 288 _ hn hps

omit [Host] in
private theorem claimCopy {p q : BitVec 64} {c : KeccakClaimW} (h : ClaimAt d.dmem p c)
    (hc : NativeRustcVm.BytesAt d'.dmem q (bytesOf d.dmem p claimBytes)) : ClaimAt d'.dmem q c :=
  claimTransport h (fun i _ hi hx ↦ bytes_copy (o := i) hx hc hi)

omit [Host] in
private theorem claimSame {p : BitVec 64} {c : KeccakClaimW} (h : ClaimAt d.dmem p c)
    (hs : Same d.dmem d'.dmem p claimBytes) : ClaimAt d'.dmem p c :=
  claimTransport h (fun i bs hi hx ↦ BytesAt.of_same hx (hs.sub (o := i) (k := bs.length) hi) le_rfl)

omit [Host] in
private theorem weightsCopy {p q : BitVec 64} {c : KeccakClaimW} (h : WeightsAt d.dmem p c)
    (hc : NativeRustcVm.BytesAt d'.dmem q (bytesOf d.dmem p weightsBytes)) : WeightsAt d'.dmem q c := by
  refine ⟨h.1, ?_⟩
  have hs : (c.weights.toList.flatMap NativeRustcVm.ewBytes).length = weightsBytes := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.1]; rfl
  rw [← hs, NativeRustcVmX64.bytesOf_eq h.2] at hc
  exact hc

omit [Host] in
private theorem weightsSame {p : BitVec 64} {c : KeccakClaimW} (h : WeightsAt d.dmem p c)
    (hs : Same d.dmem d'.dmem p weightsBytes) : WeightsAt d'.dmem p c :=
  ⟨h.1, ews_same h.2 hs (by rw [h.1]; decide)⟩

omit [Host] in
private theorem copySameDecide [Labels] (hp : VerifyKeccakPre a s inst values m)
    {rs : List CopySlice} (h : CopyChange m d d' rs) (r : CopySlice) (hr : r.fits)
    (ha : rs.all (fun t ↦ decide (t.fits ∧ r.apart t)) = true) :
    Same d.dmem d'.dmem (r.region m).addr (r.region m).size :=
  copySame hp h r hr (fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp ha t ht))

omit [Host] in
private theorem copyRegs [Labels] {E : Env} {T : SState} {dc df : MachineData} (hm : Match E T dc)
    (hs : Saved dc df) (r : Reg64) (hr : calleeSaved r = true) (e : Sym) (h : T.reg r = some e) :
    reg df r = e.eval E := (hs.1 r hr).trans (hm.regs r e h)

omit [Host] in
private theorem writeLimb [Labels] {E : Env} {T : SState} (hm : Match E T d)
    (he : E.regions[0]? = some (frontBase m, 2600)) {i : Nat} {e : Sym} (hw : i + 8 ≤ 2600)
    (h : ∀ j < 8, findWrite 0 (i + j) T.mem = some (e, j)) {w : UInt64} (hval : e.eval E = w.toBitVec) :
    WordAt d.dmem (off (frontBase m) i) w := by
  have hh := wordAt_write hm he hw h
  rwa [hval, UInt64.ofBitVec_toBitVec] at hh

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Copy the returned claim through temporary storage to both claim slots, and initialize the
running weights from the initial weights. -/
theorem runClaimCopies (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m)
    (mc : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {first : KeccakClaimW} {committed : EW} (he : CopyEntry m a tr first committed inputs d)
    {Q : MachineState → Prop}
    (cont : ∀ d', LayerEntry m a tr first committed inputs d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b20Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b16Offset)⟩ := by
  let rs := argRest m ++ [(gotAddr "memcpy", 8)]
  let E16 := frontEnv m d rs (Host.addrOf (k + (b16Offset + b16.length))).toBitVec
  have H16 : E16.WF := gotCopyWf hpre he.frame
  have M16 : Match E16 gotS d := gotCopyMatch hpre he.frame
  have hscaled : E16.load 1 8 8 = keccakScaled m :=
    frontLoadArg hpre he.frame (i := 1) (by decide) [(gotAddr "memcpy", 8)]
  refine copyBlock hp hpre mc he.frame b16_in_code (by simp [b16]) front_b16 rfl H16 M16
    (by decide +kernel) (offs := [48, 72, 88]) ?_ (.frame 1776 768) (.frame 240 768)
    (by decide) (by decide) (by decide) ?_ rfl ?_
    (fun _ hm ↦ (hm.regs .rdi _ rfl).trans (eval_ptr0 1776))
    (fun _ hm ↦ (hm.regs .rsi _ rfl).trans (eval_ptr0 240))
    (fun _ hm ↦ congrArg BitVec.toNat (hm.regs .rdx _ rfl)) ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  · intro i n hh; cases hh; decide
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  intro c16 d16 hm16 hsv16 hf16 hs16 hk16 hΔ16 hb16
  rw [b16_next]
  have hT16 : ClaimAt d16.dmem (off (frontBase m) 1776) first := claimCopy he.claim hb16
  have hB16 : reg d16 .rbx = off (frontBase m) 1776 :=
    (copyRegs hm16 hsv16 .rbx rfl _ rfl).trans (eval_ptr0 1776)
  have hG16 : reg d16 .r13 = (Labels.label "memcpy").toBitVec := copyRegs hm16 hsv16 .r13 rfl _ rfl
  have hScale16 : reg d16 .r15 = keccakScaled m := (copyRegs hm16 hsv16 .r15 rfl _ rfl).trans hscaled
  have hInput16 : reg d16 .rbp = inputs.2.c1.toBitVec :=
    (copyRegs hm16 hsv16 .rbp rfl _ rfl).trans he.inputHi
  have hTr16 : reg d16 .r12 = reg m .rdi := (copyRegs hm16 hsv16 .r12 rfl _ rfl).trans he.transcriptReg
  have hCm0 : WordAt c16.dmem (off (frontBase m) 72) committed.c0 :=
    writeLimb hm16 rfl (e := .reg .r14) (by decide) (by decide +kernel) he.committedLo
  have hCm1 : WordAt c16.dmem (off (frontBase m) 88) committed.c1 :=
    writeLimb hm16 rfl (e := .reg .r15) (by decide) (by decide +kernel) he.committedHi
  let E17 := frontEnv m d16 [] (Host.addrOf (k + (b17Offset + b17.length))).toBitVec
  have H17 : E17.WF := fr_wf0 hf16 hpre.1 frame_le
  have M17 : Match E17 copyS d16 := copyMatch hf16 hG16
  refine copyBlock hp hpre mc hf16 b17_in_code (by simp [b17]) front_b17 rfl H17 M17
    (by decide +kernel) (offs := [48]) ?_ (.frame 1008 768) (.frame 1776 768)
    (by decide) (by decide) (by decide) ?_ rfl ?_
    (fun _ hm ↦ (hm.regs .rdi _ rfl).trans (eval_ptr0 1008))
    (fun _ hm ↦ (hm.regs .rsi _ rfl).trans hB16)
    (fun _ hm ↦ congrArg BitVec.toNat (hm.regs .rdx _ rfl)) ?_
  · intro w hw; rcases List.mem_singleton.mp hw with rfl; decide
  · intro i n hh; cases hh; decide
  · intro i hi; rcases List.mem_singleton.mp hi with rfl; decide
  intro c17 d17 hm17 hsv17 hf17 _ hk17 hΔ17 hb17
  rw [b17_next]
  have hI17 : ClaimAt d17.dmem (off (frontBase m) 1008) first := claimCopy hT16 hb17
  have hT17 := claimSame hT16 (copySameDecide hpre hΔ17 (.frame 1776 768) (by decide) (by decide))
  have hB17 : reg d17 .rbx = off (frontBase m) 1776 := (copyRegs hm17 hsv17 .rbx rfl _ rfl).trans hB16
  have hG17 : reg d17 .r13 = (Labels.label "memcpy").toBitVec := copyRegs hm17 hsv17 .r13 rfl _ rfl
  let E18 := frontEnv m d17 [] (Host.addrOf (k + (b18Offset + b18.length))).toBitVec
  have H18 : E18.WF := fr_wf0 hf17 hpre.1 frame_le
  have M18 : Match E18 copyS d17 := copyMatch hf17 hG17
  refine copyBlock hp hpre mc hf17 b18_in_code (by simp [b18]) front_b18 rfl H18 M18
    (by decide +kernel) (offs := [48]) ?_ (.frame 232 768) (.frame 1776 768)
    (by decide) (by decide) (by decide) ?_ rfl ?_
    (fun _ hm ↦ (hm.regs .rdi _ rfl).trans (eval_ptr0 232))
    (fun _ hm ↦ (hm.regs .rsi _ rfl).trans hB17)
    (fun _ hm ↦ congrArg BitVec.toNat (hm.regs .rdx _ rfl)) ?_
  · intro w hw; rcases List.mem_singleton.mp hw with rfl; decide
  · intro i n hh; cases hh; decide
  · intro i hi; rcases List.mem_singleton.mp hi with rfl; decide
  intro c18 d18 hm18 hsv18 hf18 _ hk18 hΔ18 hb18
  rw [b18_next]
  have hR18 : ClaimAt d18.dmem (off (frontBase m) 232) first := claimCopy hT17 hb18
  have hG18 : reg d18 .r13 = (Labels.label "memcpy").toBitVec := copyRegs hm18 hsv18 .r13 rfl _ rfl
  have hRr18 : reg d18 .r14 = off (frontBase m) 232 :=
    (copyRegs hm18 hsv18 .r14 rfl _ rfl).trans (eval_ptr0 232)
  let E19 := frontEnv m d18 (argRest m) (Host.addrOf (k + (b19Offset + b19.length))).toBitVec
  have H19 : E19.WF := frontWfArgs hpre hf18
  have M19 : Match E19 copyArgsS d18 := copyMatchArgs hf18 hG18
  have hscratch : E19.load 1 0 8 = keccakScratch m := frontLoadArg hpre hf18 (i := 0) (by decide)
  refine copyBlock hp hpre mc hf18 b19_in_code (by simp [b19]) front_b19 rfl H19 M19
    (by decide +kernel) (offs := [48]) ?_ (.scratch weightsOff weightsBytes) (.scratch 0 weightsBytes)
    (by decide) (by decide) (by decide) (by intros i n h; cases h) rfl ?_
    (fun _ hm ↦ (hm.regs .rdi _ rfl).trans ?_)
    (fun _ hm ↦ (hm.regs .rsi _ rfl).trans ?_)
    (fun _ hm ↦ congrArg BitVec.toNat (hm.regs .rdx _ rfl)) ?_
  · intro w hw; rcases List.mem_singleton.mp hw with rfl; decide
  · intro i hi; rcases List.mem_singleton.mp hi with rfl; decide
  · change E19.load 1 0 8 + 25600#64 = off (keccakScratch m) weightsOff
    rw [hscratch]
    rfl
  · exact hscratch.trans (off_zero _).symm
  intro c19 d19 hm19 hsv19 hf19 _ hk19 hΔ19 hb19
  rw [b19_next]
  have Δtail := chain (chain hΔ17 hΔ18) hΔ19
  have Δhead := chain (chain hΔ16 hΔ17) hΔ18
  have Δall := chain Δhead hΔ19
  have hwSame := copySameDecide hpre Δhead (.scratch 0 weightsBytes) (by decide) (by decide)
  have hwInit : WeightsAt d18.dmem (keccakScratch m) first :=
    weightsSame he.weights (by simpa only [CopySlice.region, scratchSlice, off_zero] using hwSame)
  have hcore := copyCoreKeep hpre Δall (kept_trans (kept_trans hk16 hk17) (kept_trans hk18 hk19))
    he.core (fun r hr ↦ by
      let ok (t : CopySlice) := decide (t.fits ∧ (.frame 64 8 : CopySlice).apart t ∧
        (.frame 80 8 : CopySlice).apart t ∧ (.frame 96 8 : CopySlice).apart t ∧ (.scratch 143104 336 : CopySlice).apart t)
      exact of_decide_eq_true ((List.all_eq_true (p := ok)).mp (by decide +revert) r hr))
  refine cont d19 ⟨hf19, hcore.transcript, ?_, ?_, ?_, ?_, hcore.inputWeights, hcore.inputWeightsLen,
    hcore.log, hcore.instAddr, ?_, ?_, hcore.inputValueLo, ?_, ?_, ?_, ?_⟩
  · exact claimSame hI17 (copySameDecide hpre (chain hΔ18 hΔ19) (.frame 1008 768) (by decide) (by decide))
  · exact claimSame hR18 (copySameDecide hpre hΔ19 (.frame 232 768) (by decide) (by decide))
  · have hh := copySameDecide hpre hΔ19 (.scratch 0 weightsBytes) (by decide) (by decide)
    exact weightsSame hwInit (by simpa only [CopySlice.region, scratchSlice, off_zero] using hh)
  · exact weightsCopy hwInit (by simpa only [CopySlice.region, scratchSlice, off_zero] using hb19)
  · exact WordAt.of_same hCm0 (copySameDecide hpre (chain hs16 Δtail) (.frame 72 8) (by decide) (by decide)) le_rfl
  · exact WordAt.of_same hCm1 (copySameDecide hpre (chain hs16 Δtail) (.frame 88 8) (by decide) (by decide)) le_rfl
  · exact (copyRegs hm19 hsv19 .rbp rfl _ rfl).trans
      ((copyRegs hm18 hsv18 .rbp rfl _ rfl).trans ((copyRegs hm17 hsv17 .rbp rfl _ rfl).trans hInput16))
  · exact (copyRegs hm19 hsv19 .r12 rfl _ rfl).trans
      ((copyRegs hm18 hsv18 .r12 rfl _ rfl).trans ((copyRegs hm17 hsv17 .r12 rfl _ rfl).trans hTr16))
  · exact (copyRegs hm19 hsv19 .r14 rfl _ rfl).trans hRr18
  · exact (copyRegs hm19 hsv19 .r15 rfl _ rfl).trans
      ((copyRegs hm18 hsv18 .r15 rfl _ rfl).trans ((copyRegs hm17 hsv17 .r15 rfl _ rfl).trans hScale16))


end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
