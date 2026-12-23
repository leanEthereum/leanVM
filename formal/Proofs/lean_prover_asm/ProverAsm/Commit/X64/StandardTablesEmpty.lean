module

public import ProverAsm.Commit.X64.StandardTablesCall
public import ProverAsm.Commit.X64.StandardTablesPart2

/-!
# `standard`'s tables' loop: the empty parts

A part with no entries (row `i` with `L = tL dim i ≤ 8 t` entries past its first) has the table of 256 zeros
(`tW_zero`). The code clears it with `memset`: from `b51` part 0 (`L = 0`), from `b52` part 1 (`L ≤ 8`), from `b53`
part 2 (`L ≤ 16`); `b54` then sets up the copy (`D2`).

- `Emp t`: the row's state, the buffer's first `256 t` words, the parts from part `t` on empty;
- `emp_call`: a `memset` of part `t`'s 256 words;
- `b54_ok`, `b53_ok`, `b52_ok`, `b51_ok`: the blocks, each to the copy.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

public section

/-- **A word of an empty part is zero.** -/
theorem tW_zero {dim i t v : Nat} (hL : tL dim i ≤ 8 * t) (hv : 256 * t ≤ v) (hv' : v < 768) :
    (tW dim i).getD v 0 = 0 := by
  have ht : v / 256 < 3 := by omega
  have hx : v % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [show v = 256 * (v / 256) + v % 256 by omega, tW_getD ht hx]
  have : partW dim i (v / 256) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_partW]
    unfold tL at hL
    have : t ≤ v / 256 := by omega
    omega
  rw [this, spanW_nil]

end

@[expose] public section

section
variable [Kraken.Labels]

/-- **The parts from part `t` on empty**: the row's state, the buffer's first `256 t` words. -/
structure Emp (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P T : BitVec 64) (i t : Nat) (d : MachineData) : Prop extends TRow rt S σ0 dim m0 σ B P T i d where
  buf : Buf d.dmem m0 dim i (256 * t)
  rs : Slots d.dmem m0 rsOffs (rsVals dim i)
  r15 : reg d .r15 = rowP P dim i
  emp : tL dim i ≤ 8 * t

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P T : BitVec 64} {i : Nat}

/-- A frame word is none of the return address's bytes below the frame's base. -/
theorem ret_out (c : Env0 rt S σ0 dim m0) {o : Nat} (ho : o + 8 ≤ 6640) :
    ∀ j < 8, ¬ InRange (frameLo m0) 8 (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj hin
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have := c.rsp
  have := c.hS
  rw [inRange_iff (by omega), addr_add, Sym.toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **A `memset` of part `t`'s 256 words**, at the call after a block that writes the return address only and
keeps R15: `Emp (t + 1)` after the return. -/
theorem emp_call (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hms : MemsetSpec Sc) {t : Nat}
    (ht : t < 3) {d0 : MachineData} (h : Emp rt S σ0 dim m0 σ B P T i t d0) {env : Env} {next : Int64}
    {st : MachineState} (hs : SameOutside d0.dmem st.data.dmem (InRange (frameLo m0) 8))
    (hk : Kept d0.dmem st.data.dmem) (hrsp : rspOf st.data = frameLo m0)
    (hdi : reg st.data .rdi = fbase m0 + BitVec.ofNat 64 (440 + 8 * (256 * t)))
    (hdx : reg st.data .rdx = BitVec.ofNat 64 2048) (hsi : reg st.data .rsi = 0) (hdf : st.data.df = false)
    (h15 : reg st.data .r15 = reg d0 .r15) (hpc : PcOk env (.call "memset") next st) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Emp rt S σ0 dim m0 σ B P T i (t + 1) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hemp := h.emp
  have hs' : SameOutside d0.dmem st.data.dmem (InRange (frameLo m0) 448) := fun p hp => hs p fun h' => hp (by
    unfold InRange at h' ⊢; omega)
  have hdxn : (reg st.data .rdx).toNat = 2048 := by rw [hdx]; rfl
  have kw : ∀ o, o + 8 ≤ 6640 → ∀ x, W d0.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      W st.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun o ho x hx => W_keep hx hs (ret_out c ho)
  have hdim : W st.data.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim) :=
    kw 0 (by omega) _ (by simpa using h.hdim)
  have hsl : Slots st.data.dmem m0 trOffs (trVals dim B P T (reg m0 .rdi) i) := fun p hp => by
    have ho := (List.of_mem_zip hp).1
    simp only [trOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
    exact kw p.1 (by omega) _ (h.sl p hp)
  refine call_then hpc hms (h.memset_pre c hSc hs' hk hrsp (u := 256 * t) (n := 2048) (by omega) hdi hdxn hdf)
    fun s hpcs hrsps ⟨hq, hdfs⟩ => ?_
  have hrsp' : rspOf s.data = fbase m0 := by rw [hrsps, hrsp, fbase_eq]
  obtain ⟨hT, kf, hz, hsv⟩ := h.memset_post c hSc hs' hk hdim hsl hrsp (u := 256 * t) (n := 2048) (by omega)
    (by omega) hdi hdxn hsi hq hrsp' hdfs
  refine cont s hpcs { hT with
    buf := fun v hv => by
      rcases Nat.lt_or_ge v (256 * t) with h' | h'
      · exact kf _ (by omega) (.inl (by omega)) _ (kw _ (by omega) _ (h.buf v h'))
      · rw [tW_zero hemp h' (by omega)]
        exact hz v h' (by omega)
    rs := fun p hp => by
      have ho := (List.of_mem_zip hp).1
      simp only [rsOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
      exact kf p.1 (by omega) (.inl (by omega)) _ (kw p.1 (by omega) _ (h.rs p hp))
    r15 := (hsv .r15 rfl).trans (h15.trans h.r15)
    emp := by omega } hsv

variable (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) (hms : MemsetSpec Sc)
include hp c hSc hms

omit hSc hms in
/-- **`b54`**: the buffer full of the row's tables, then the copy. -/
theorem b54_ok {st : MachineState} (h : Emp rt S σ0 dim m0 σ B P T i 3 st.data)
    (hpc : st.pc = Host.addrOf (k + b54Offset)) : Eventually (step1 Host.exe) (D2 k rt S σ0 dim m0 σ B P T i) st := by
  have hwf := frame_wf c h.traj
  refine exec_at (b54_in_code.trans hp.1 (by simp [b54])) u54.run hwf (fun _ h => by rw [u54_exit] at h; cases h)
    hpc (frame_match h.rsp) fun s hm hpc' => ?_
  obtain ⟨hsi, hsp, h12, hk⟩ := u54_regs
  have hd : s.data.dmem = st.data.dmem := hm.dmem_eq hwf u54_mem
  rw [u54_exit] at hpc'
  exact .done _ { h.toTRow.same hd ((hm.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm.df with
    pc := by rw [hpc', Nat.add_assoc, b54_next]
    buf := hd ▸ h.buf
    rs := hd ▸ h.rs
    r12 := (hm.regs .r12 _ h12).trans (load_frame (o := 168) rfl (h.rs.get (by simp [rsOffs, rsVals])))
    rsi := (hm.regs .rsi _ hsi).trans (by
      show frameLo m0 + BitVec.ofInt 64 448 = _; rw [fbase_eq, addr_add]; rfl)
    r15 := (hm.regs .r15 _ (hk .r15 (by simp))).trans h.r15 }

omit hp in
/-- **A `memset` from `rbxS`** (`b52`, `b53`): `memset`'s address in RBX, part `t`'s 256 words. -/
theorem rbx_call {t : Nat} (ht : t < 3) {b : List Directive} {off : Nat} (hb : b.IsInfixAt Host.prog (k + off))
    {S' : SState} (hx : exec b rbxS = some (S', .call "memset"))
    (hdx : S'.reg .rdx = some (.lit 2048)) (hsi : S'.reg .rsi = some (.lit 0))
    {o : Int} (hdi : S'.reg .rdi = some (.ptr 0 o)) (ho : BitVec.ofInt 64 o = BitVec.ofNat 64 (8 + (440 + 8 * (256 * t))))
    (hsp : S'.reg .rsp = some (.ptr 0 0)) (hbx' : S'.reg .rbx = some (.label "memset"))
    (h15 : S'.reg .r15 = some (.reg .r15)) (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩])
    {st : MachineState} (h : Emp rt S σ0 dim m0 σ B P T i t st.data) (hpc : st.pc = Host.addrOf (k + off))
    (hbx : reg st.data .rbx = (Kraken.label! "memset").toBitVec) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + off + b.length) → Emp rt S σ0 dim m0 σ B P T i (t + 1) st'.data →
      reg st'.data .rbx = (Kraken.label! "memset").toBitVec → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  set ret := (Host.addrOf (k + off + b.length)).toBitVec
  have hwf := frame_wf c h.traj ret
  have hm : Match (frameEnv m0 st.data ret) rbxS st.data :=
    match_ofMachine (m := st.data) (regions := [(frameLo m0, 6648)]) (sregions := [6648])
      (known := [(.rsp, .ptr 0 8), (.rbx, .label "memset")]) (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, trivial⟩ ⟨h.rsp.trans (by rw [fbase_eq]; rfl), hbx, trivial⟩ trivial trivial trivial
  refine exec_at hb hx hwf (fun _ _ => rfl) hpc hm fun s hm' hpc' => ?_
  have hs := same_of_writes hm' hwf.toWFRo (L := 8) rfl (by omega) (by rw [hmem]; decide)
  refine emp_call c hSc hms ht h hs (hm'.kept hwf) ((hm'.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]))
    ((hm'.regs .rdi _ hdi).trans (by
      show frameLo m0 + BitVec.ofInt 64 o = _
      rw [ho, fbase_eq, addr_add]))
    (hm'.regs .rdx _ hdx) (hm'.regs .rsi _ hsi) (hm'.df.trans h.df) (hm'.regs .r15 _ h15) hpc'
    fun s' hpc2 hE hsv => cont s' hpc2 hE ((hsv .rbx rfl).trans (hm'.regs .rbx _ hbx'))

/-- **`b53`**: part 2 cleared, then `b54`. -/
theorem b53_ok {st : MachineState} (h : Emp rt S σ0 dim m0 σ B P T i 2 st.data)
    (hpc : st.pc = Host.addrOf (k + b53Offset)) (hbx : reg st.data .rbx = (Kraken.label! "memset").toBitVec) :
    Eventually (step1 Host.exe) (D2 k rt S σ0 dim m0 σ B P T i) st := by
  obtain ⟨hbx', hdx, hsi, hdi, hsp, hk⟩ := u53_regs
  exact rbx_call c hSc hms (t := 2) (by omega) (b53_in_code.trans hp.1 (by simp [b53])) (u53.run.trans
    (by rw [u53_exit])) hdx hsi hdi rfl hsp hbx' (hk .r15 (by simp)) u53_mem h hpc hbx fun s hpc' hE _ =>
    b54_ok hp c hE (by rw [hpc', Nat.add_assoc, b53_next])

/-- **`b52`**: part 1 cleared, then part 2 (`b53`). -/
theorem b52_ok {st : MachineState} (h : Emp rt S σ0 dim m0 σ B P T i 1 st.data)
    (hpc : st.pc = Host.addrOf (k + b52Offset)) (hbx : reg st.data .rbx = (Kraken.label! "memset").toBitVec) :
    Eventually (step1 Host.exe) (D2 k rt S σ0 dim m0 σ B P T i) st := by
  obtain ⟨hbx', hdx, hsi, hdi, hsp, hk⟩ := u52_regs
  exact rbx_call c hSc hms (t := 1) (by omega) (b52_in_code.trans hp.1 (by simp [b52])) (u52.run.trans
    (by rw [u52_exit])) hdx hsi hdi rfl hsp hbx' (hk .r15 (by simp)) u52_mem h hpc hbx fun s hpc' hE hbx2 =>
    b53_ok hp c hSc hms hE (by rw [hpc', Nat.add_assoc, b52_next]) hbx2

/-- **`b51`**: part 0 cleared (the row has no entries past its first), then part 1 (`b52`). -/
theorem b51_ok {st : MachineState} (h : Emp rt S σ0 dim m0 σ B P T i 0 st.data)
    (hpc : st.pc = Host.addrOf (k + b51Offset)) (h13 : reg st.data .r13 = fbase m0 + BitVec.ofNat 64 440) :
    Eventually (step1 Host.exe) (D2 k rt S σ0 dim m0 σ B P T i) st := by
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  set ret := (Host.addrOf (k + b51Offset + b51.length)).toBitVec
  obtain ⟨hwf, hm⟩ := gotEnv_ok c h.traj h.rsp (l := "memset") (by simp [runtimeSyms]) ret
  refine exec_at_ro (b51_in_code.trans hp.1 (by simp [b51])) u51.run hwf (fun _ _ => rfl) hpc hm fun s hm' hpc' => ?_
  obtain ⟨hbx', hdx, hsi, hdi, hsp, hk⟩ := u51_regs
  have hs := same_of_writes hm' hwf (L := 8) rfl (by omega) (by rw [u51_mem]; decide)
  rw [u51_exit] at hpc'
  refine emp_call c hSc hms (t := 0) (by omega) h hs (hm'.kept_ro hwf) ((hm'.regs .rsp _ hsp).trans (by
      show frameLo m0 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]))
    ((hm'.regs .rdi _ hdi).trans h13) (hm'.regs .rdx _ hdx) (hm'.regs .rsi _ hsi) (hm'.df.trans h.df)
    (hm'.regs .r15 _ (hk .r15 (by simp))) hpc' fun s' hpc2 hE hsv => ?_
  exact b52_ok hp c hSc hms hE (by rw [hpc2, Nat.add_assoc, b51_next])
    ((hsv .rbx rfl).trans (hm'.regs .rbx _ hbx'))

end

end

end ProverAsm.Commit.X64.Standard
