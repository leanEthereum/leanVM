module

public import ProverAsm.Commit.X64.StandardTablesEmpty

/-!
# `standard`'s tables' loop: a row's head

Row `i` starts at `b57` (`RH i`): the row's counts from `i`, its length `dim - i` and its entries past the first,
`L = tL dim i`. `b57` checks that the row fits in what is left of the vector (`label_102` never runs: it does,
`row_bound`) and keeps the row's length in bytes; `b58` keeps the counts the parts read, then clears the buffer with
`memset`; `b59` goes to `b51` when `L = 0` (every part empty), else to part 0's set-up (`AtB60`).

- `ite_ult`, `ite_nult`: `cmovb` as a minimum;
- `W_keep_block`: a frame word a block does not write;
- `rowHead_ok`: from `RH i` to the copy (`D2`) or to `AtB60`.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64

@[expose] public section

/-- The frame words `b58` keeps for part 0's set-up. -/
def lnOffs : List Nat := [16, 32, 56]

/-- Their values: part 0's entries, `min 16 L` twice. -/
def lnVals (L : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (c0 L), BitVec.ofNat 64 (min 16 L), BitVec.ofNat 64 (min 16 L)]

section
variable [Kraken.Labels] [Host]
variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B P T : BitVec 64) (i : Nat)

/-- **Row `i`'s head** (`b57`): row `i`'s state, its index, its entries past its first, its length in bytes, the
vector's entries from it, `dim`, its first entry. -/
structure RH (st : MachineState) : Prop extends TRow rt S σ0 dim m0 σ B P T i st.data where
  pc : st.pc = Host.addrOf (k + b57Offset)
  rcx : reg st.data .rcx = BitVec.ofNat 64 i
  rsi : reg st.data .rsi = BitVec.ofNat 64 (tL dim i)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * (dim - i))
  rdi : reg st.data .rdi = BitVec.ofNat 64 (nOf dim - aOf dim i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 dim
  r15 : reg st.data .r15 = rowP P dim i

/-- **Part 0's set-up** (`b60`), row `i` with at least one entry past its first. -/
structure AtB60 (st : MachineState) : Prop extends TRow rt S σ0 dim m0 σ B P T i st.data where
  pc : st.pc = Host.addrOf (k + b60Offset)
  rs : Slots st.data.dmem m0 rsOffs (rsVals dim i)
  ln : Slots st.data.dmem m0 lnOffs (lnVals (tL dim i))
  hL : 1 ≤ tL dim i
  rbx : reg st.data .rbx = BitVec.ofNat 64 (c0 (tL dim i))
  r8 : reg st.data .r8 = BitVec.ofNat 64 (c0 (tL dim i))
  rbp : reg st.data .rbp = BitVec.ofNat 64 (min 24 (tL dim i))
  r12 : reg st.data .r12 = BitVec.ofNat 64 (min 24 (tL dim i))
  r15 : reg st.data .r15 = rowP P dim i

end

end

public section

/-- `cmovb`: the minimum. -/
theorem ite_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min b a) := by
  rw [ult_ofNat ha hb]
  by_cases h : a < b
  · simp only [h, decide_true, ↓reduceIte]; congr 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega

/-- `cmovae`: the minimum. -/
theorem ite_nult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if !CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then BitVec.ofNat 64 b else BitVec.ofNat 64 a) =
      BitVec.ofNat 64 (min b a) := by
  rw [ult_ofNat ha hb]
  by_cases h : a < b
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; congr 1; omega

section
variable [Kraken.Labels] {m0 : MachineData}

/-- **A frame word a block does not write** is kept. -/
theorem W_keep_block {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hwf : env.WFRo)
    (hb : env.regions[0]? = some (frameLo m0, 6648)) (hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64) {o : Nat}
    {x : BitVec 64} (h : W env.mem0 (fbase m0 + BitVec.ofNat 64 o) x)
    (hos : (decide (o + 8 ≤ 6640) &&
      S'.mem.all (fun w => w.r == 0 && (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true) :
    W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
  (Slots.keep_block hm hwf hb hnw (os := [o]) (xs := [x]) (fun p hp => by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp; exact h) (by simpa using hos)).head

/-- **A frame word a block wrote**: its value, in an environment whose region 0 is the frame. -/
theorem W_write0 {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (hb : env.regions[0]? = some (frameLo m0, 6648)) {o : Nat} (ho : o + 8 ≤ 6640) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (8 + o + i) S'.mem = some (v, i)) {x : BitVec 64} (hv : v.eval env = x) :
    W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x := by
  have := W_of_findWrite hm (r := 0) (n := 6648) hb (off := 8 + o) (by omega) hw
  rw [hv, frame_addr] at this
  exact this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {dim : Nat} {m0 : MachineData} {σ : RtState}
  {B P T : BitVec 64} {i : Nat}

/-- **Row `i`'s head** (`b57`, `b58` and its `memset`, `b59`): the copy, every part empty, or part 0's set-up. -/
theorem rowHead_ok (hp : Placed code k) (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S)
    (hms : MemsetSpec Sc) {st : MachineState} (h : RH k rt S σ0 dim m0 σ B P T i st) :
    Eventually (step1 Host.exe) (fun s => D2 k rt S σ0 dim m0 σ B P T i s ∨ AtB60 k rt S σ0 dim m0 σ B P T i s) st := by
  have hl := c.dim_le
  have hlt := h.lt
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hn := nOf_ge dim (by omega) hl.1
  have hrb := row_bound (j := tL dim i) hlt (by omega) (Nat.le_refl _)
  have ha1 := aOf_succ dim i
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  unfold tL at hrb
  -- `b57`
  have hwf := frame_wf c h.traj
  refine exec_at (b57_in_code.trans hp.1 (by simp [b57])) u57.run hwf (fun _ h => by rw [u57_exit] at h; cases h)
    h.pc (frame_match h.rsp) fun s1 hm1 hpc1 => ?_
  obtain ⟨hax, hbx, hdx, hdi, hsp, hbp, h8, h10, h12, hk⟩ := u57_regs
  have hrsp1 : rspOf s1.data = fbase m0 := (hm1.regs .rsp _ hsp).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)
  obtain ⟨hT1, hs1⟩ := h.toTRow.frame c hm1 hwf.toWFRo rfl rfl hrsp1 hm1.df (by rw [u57_mem]; decide)
    (by rw [u57_mem]; decide)
  have hlen : BinOp.apply .sub .W64 (reg st.data .r9) (reg st.data .rcx) = BitVec.ofNat 64 (dim - i) := by
    rw [ap_sub, h.r9, h.rcx, sub_ofNat (by omega) (by omega)]
  have hL : BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx) =
      BitVec.ofNat 64 (tL dim i) := by
    rw [load_frame (o := 224) rfl (h.sl.get (x := BitVec.ofNat 64 (dim - 1)) (by simp [trOffs, trVals])), ap_sub, h.rcx,
      sub_ofNat (by omega) (by omega)]
    exact congrArg _ (by unfold tL; omega)
  rw [u57_exit] at hpc1
  simp only [PcOk] at hpc1
  rw [show (SBool.cmp .ult .W64 (.reg .rdi) (.bin .sub .W64 (.reg .r9) (.reg .rcx))).eval (frameEnv m0 st.data) =
      false by
    show CmpOp.apply .ult .W64 (reg st.data .rdi) (BinOp.apply .sub .W64 (reg st.data .r9) (reg st.data .rcx)) = false
    rw [hlen, h.rdi, ult_ofNat (by omega) (by omega), decide_eq_false (by omega)]] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
  have hax1 : reg s1.data .rax = BitVec.ofNat 64 (dim - i) := (hm1.regs .rax _ hax).trans hlen
  have hbx1 : reg s1.data .rbx = BitVec.ofNat 64 (c0 (tL dim i)) := (hm1.regs .rbx _ hbx).trans (by
    show (if CmpOp.apply .ult .W64 (reg st.data .rsi) (BitVec.ofNat 64 8) then reg st.data .rsi
      else BitVec.ofNat 64 8) = _
    rw [h.rsi, ite_ult (by unfold tL; omega) (by omega)]; rfl)
  have hdx1 : reg s1.data .rdx = BitVec.ofNat 64 (min 16 (tL dim i)) := (hm1.regs .rdx _ hdx).trans (by
    show (if CmpOp.apply .ult .W64 (reg st.data .rsi) (BitVec.ofNat 64 16) then reg st.data .rsi
      else BitVec.ofNat 64 16) = _
    rw [h.rsi, ite_ult (by unfold tL; omega) (by omega)])
  have hdi1 : reg s1.data .rdi = BitVec.ofNat 64 (nOf dim - aOf dim (i + 1)) := (hm1.regs .rdi _ hdi).trans (by
    show BinOp.apply .sub .W64 (reg st.data .rdi) (BinOp.apply .sub .W64 (reg st.data .r9) (reg st.data .rcx)) = _
    rw [hlen, ap_sub, h.rdi, sub_ofNat (by omega) (by omega)]
    exact congrArg _ (by omega))
  have hbp1 : reg s1.data .rbp = BitVec.ofNat 64 (min 24 (tL dim i)) := (hm1.regs .rbp _ hbp).trans (by
    show (if CmpOp.apply .ult .W64 (reg st.data .rsi) (BitVec.ofNat 64 24) then reg st.data .rsi
      else BitVec.ofNat 64 24) = _
    rw [h.rsi, ite_ult (by unfold tL; omega) (by omega)])
  have h81 : reg s1.data .r8 = BitVec.ofNat 64 (min 16 (tL dim i)) := (hm1.regs .r8 _ h8).trans (by
    show (if CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx))
      (BitVec.ofNat 64 16) then BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx)
      else BitVec.ofNat 64 16) = _
    rw [hL, ite_ult (by unfold tL; omega) (by omega)])
  have h101 : reg s1.data .r10 = BitVec.ofNat 64 (c0 (tL dim i)) := (hm1.regs .r10 _ h10).trans (by
    show (if CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx))
      (BitVec.ofNat 64 8) then BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx)
      else BitVec.ofNat 64 8) = _
    rw [hL, ite_ult (by unfold tL; omega) (by omega)]; rfl)
  have h121 : reg s1.data .r12 = BitVec.ofNat 64 (min 24 (tL dim i)) := (hm1.regs .r12 _ h12).trans (by
    show (if !CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx))
      (BitVec.ofNat 64 24) then BitVec.ofNat 64 24
      else BinOp.apply .sub .W64 ((frameEnv m0 st.data).load 0 232 8) (reg st.data .rcx)) = _
    rw [hL, ite_nult (by unfold tL; omega) (by omega)])
  have hreg1 : ∀ r ∈ [Reg64.rcx, .rsi, .r9, .r11, .r13, .r14, .r15], reg s1.data r = reg st.data r :=
    fun r hr => hm1.regs r _ (hk r hr)
  have w168 : W s1.data.dmem (fbase m0 + BitVec.ofNat 64 168) (BitVec.ofNat 64 (8 * (dim - i))) :=
    W_frame_write hm1 (o := 168) (by omega) (v := .reg .rdx) (by rw [u57_mem]; decide) h.rdx
  -- `b58`
  set ret := (Host.addrOf (k + b58Offset + b58.length)).toBitVec
  obtain ⟨hwf2, hm2⟩ := gotEnv_ok c hT1.traj hrsp1 (l := "memset") (by simp [runtimeSyms]) ret
  refine exec_at_ro (b58_in_code.trans hp.1 (by simp [b58])) u58.run hwf2 (fun _ _ => rfl)
    (by rw [hpc1, Nat.add_assoc, b57_next]) hm2 fun s2 hm2' hpc2 => ?_
  obtain ⟨-, hdx2, hsi2, hdi2, hsp2, h132, h142, hk2⟩ := u58_regs
  have hrsp2 : rspOf s2.data = frameLo m0 := (hm2'.regs .rsp _ hsp2).trans (by
    show frameLo m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hs2 : SameOutside s1.data.dmem s2.data.dmem (InRange (frameLo m0) 448) :=
    same_of_writes hm2' hwf2 (L := 448) rfl (by omega) (by rw [u58_mem]; decide)
  have hdim2 : W s2.data.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim) :=
    W_keep_block hm2' hwf2 rfl hnw (show W s1.data.dmem _ _ by simpa using hT1.hdim) (by rw [u58_mem]; decide)
  have hsl2 : Slots s2.data.dmem m0 trOffs (trVals dim B P T (reg m0 .rdi) i) :=
    Slots.keep_block hm2' hwf2 rfl hnw hT1.sl (by rw [u58_mem]; decide)
  have hreg2 : ∀ r ∈ [Reg64.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15], reg s2.data r = reg s1.data r :=
    fun r hr => hm2'.regs r _ (hk2 r hr)
  have hbuf : reg s2.data .r13 = fbase m0 + BitVec.ofNat 64 (440 + 8 * 0) := (hm2'.regs .r13 _ h132).trans (by
    show frameLo m0 + BitVec.ofInt 64 448 = _; rw [fbase_eq, addr_add]; rfl)
  have h142' : reg s2.data .r14 = BitVec.ofNat 64 (tL dim i) := (hm2'.regs .r14 _ h142).trans (by
    show BinOp.apply .add .W64 (reg s1.data .rax) (BitVec.ofNat 64 18446744073709551615) = _
    rw [ap_add, hax1, add_neg_ofNat (c := 1) (by norm_num) (by omega) (by omega)]; rfl)
  -- The frame words `b57`, `b58` set below the buffer.
  have kw : ∀ {o v x}, o + 8 ≤ 440 → (∀ j < 8, findWrite 0 (8 + o + j) u58.out.mem = some (v, j)) →
      v.eval (gotEnv m0 s1.data "memset" ret) = x → W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun ho hw hv => W_write0 hm2' rfl (by omega) hw hv
  have w160 := kw (o := 160) (v := .reg .rax) (by omega) (by rw [u58_mem]; decide) hax1
  have w240 := kw (o := 240) (v := .reg .rdi) (by omega) (by rw [u58_mem]; decide) hdi1
  have w248 := kw (o := 248) (v := .reg .rsi) (by omega) (by rw [u58_mem]; decide)
    ((hreg1 .rsi (by simp)).trans h.rsi)
  have w256 := kw (o := 256) (v := .reg .rcx) (by omega) (by rw [u58_mem]; decide)
    ((hreg1 .rcx (by simp)).trans h.rcx)
  have w16 := kw (o := 16) (v := .reg .r10) (by omega) (by rw [u58_mem]; decide) h101
  have w32 := kw (o := 32) (v := .reg .r8) (by omega) (by rw [u58_mem]; decide) h81
  have w56 := kw (o := 56) (v := .reg .rdx) (by omega) (by rw [u58_mem]; decide) hdx1
  have w168' : W s2.data.dmem (fbase m0 + BitVec.ofNat 64 168) (BitVec.ofNat 64 (8 * (dim - i))) :=
    W_keep_block hm2' hwf2 rfl hnw w168 (by rw [u58_mem]; decide)
  rw [u58_exit] at hpc2
  have hdxn : (reg s2.data .rdx).toNat = 6144 := by
    rw [show reg s2.data .rdx = BitVec.ofNat 64 6144 from hm2'.regs .rdx _ hdx2]; rfl
  have hdi2' : reg s2.data .rdi = fbase m0 + BitVec.ofNat 64 (440 + 8 * 0) := (hm2'.regs .rdi _ hdi2).trans (by
    show frameLo m0 + BitVec.ofInt 64 448 = _; rw [fbase_eq, addr_add]; rfl)
  have hdf2 : s2.data.df = false := hm2'.df.trans hT1.df
  refine call_then hpc2 hms (hT1.memset_pre c hSc hs2 (hm2'.kept_ro hwf2) hrsp2 (u := 0) (n := 6144) (by omega)
    hdi2' hdxn hdf2) fun s3 hpc3 hrsp3 ⟨hq, hdf3⟩ => ?_
  have hrsp3 : rspOf s3.data = fbase m0 := by rw [hrsp3, hrsp2, fbase_eq]
  obtain ⟨hT3, kf, -, hsv⟩ := hT1.memset_post c hSc hs2 (hm2'.kept_ro hwf2) hdim2 hsl2 hrsp2 (u := 0) (n := 6144)
    (by omega) (by omega) hdi2' hdxn (hm2'.regs .rsi _ hsi2) hq hrsp3 hdf3
  have kf' : ∀ {o x}, o + 8 ≤ 440 → W s2.data.dmem (fbase m0 + BitVec.ofNat 64 o) x →
      W s3.data.dmem (fbase m0 + BitVec.ofNat 64 o) x := fun ho hx => kf _ (by omega) (.inl (by omega)) _ hx
  have hrs : Slots s3.data.dmem m0 rsOffs (rsVals dim i) := fun p hp => by
    simp only [rsOffs, rsVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact kf' (by omega) w160
    · exact kf' (by omega) w168'
    · exact kf' (by omega) w240
    · exact kf' (by omega) w248
    · exact kf' (by omega) w256
  have hln : Slots s3.data.dmem m0 lnOffs (lnVals (tL dim i)) := fun p hp => by
    simp only [lnOffs, lnVals, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact kf' (by omega) w16
    · exact kf' (by omega) w32
    · exact kf' (by omega) w56
  have hsv' : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r15], reg s3.data r = reg s1.data r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [hsv _ rfl, hreg2 _ (by simp)]
  -- `b59`
  have hwf4 := frame_wf c hT3.traj
  refine exec_at (b59_in_code.trans hp.1 (by simp [b59])) u59.run hwf4 (fun _ h => by rw [u59_exit] at h; cases h)
    (by rw [hpc3, Nat.add_assoc, b58_next]) (frame_match hT3.rsp) fun s4 hm4 hpc4 => ?_
  obtain ⟨hsp4, h84, hk4⟩ := u59_regs
  have h143 : reg s3.data .r14 = BitVec.ofNat 64 (tL dim i) := (hsv .r14 rfl).trans h142'
  have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq hwf4 u59_mem
  have hT4 := hT3.same hd4 ((hm4.regs .rsp _ hsp4).trans (by
    show frameLo m0 + BitVec.ofInt 64 8 = _; rw [fbase_eq]; rfl)) hm4.df
  have hreg4 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg s4.data r = reg s3.data r :=
    regs_sub fun r hr => hm4.regs r _ (hk4 r hr)
  have h15 : reg s4.data .r15 = rowP P dim i := by
    rw [hreg4 .r15 (by simp), hsv' .r15 (by simp), hreg1 .r15 (by simp), h.r15]
  rw [u59_exit] at hpc4
  simp only [PcOk] at hpc4
  rw [show (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval (frameEnv m0 s3.data) =
      decide (tL dim i = 0) by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg s3.data .r14) (reg s3.data .r14)) (BitVec.ofNat 64 0) = _
    rw [h143]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [eq_ofNat (by unfold tL; omega) (by omega)]] at hpc4
  by_cases h0 : tL dim i = 0
  · rw [decide_eq_true h0] at hpc4
    simp only [↓reduceIte] at hpc4
    refine (b51_ok hp c hSc hms (st := s4) { hT4 with
      buf := fun v hv => absurd hv (by omega)
      rs := hd4 ▸ hrs
      r15 := h15
      emp := by omega } (hpc4.trans (hp.label label_44_at)) ?_).mono fun _ h => .inl h
    rw [hreg4 .r13 (by simp), hsv .r13 rfl, hbuf]
  · rw [decide_eq_false h0] at hpc4
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
    exact .done _ (.inr { hT4 with
      pc := by rw [hpc4, Nat.add_assoc, b59_next]
      rs := hd4 ▸ hrs
      ln := hd4 ▸ hln
      hL := by omega
      rbx := by rw [hreg4 .rbx (by simp), hsv' .rbx (by simp), hbx1]
      r8 := (hm4.regs .r8 _ h84).trans (by
        show (if CmpOp.apply .ult .W64 (reg s3.data .r14) (BitVec.ofNat 64 8) then reg s3.data .r14
          else BitVec.ofNat 64 8) = _
        rw [h143, ite_ult (by unfold tL; omega) (by omega)]; rfl)
      rbp := by rw [hreg4 .rbp (by simp), hsv' .rbp (by simp), hbp1]
      r12 := by rw [hreg4 .r12 (by simp), hsv' .r12 (by simp), h121]
      r15 := h15 })

end

end

end ProverAsm.Commit.X64.Standard
