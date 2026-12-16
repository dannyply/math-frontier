import EarlyLoops
namespace E137Cert.Lattice

/-- Retain the original bounds in a band that crosses the new cutoff.
    Each residue represents one job. -/
def kept (stop : ℕ) (ds : List Band) := ds.filter fun d => decide (d.lo ≤ stop)

def jobs (ds : List Band) : ℕ := (ds.map fun d => d.residues.length).sum

def tally (stop : ℕ) (ds : List Band) := (jobs ds, jobs (kept stop ds))

theorem retain {d : Band} {ds : List Band} {b stop : ℕ} (mem : d ∈ ds)
    (lo : d.lo ≤ b) (hb : b ≤ stop) : d ∈ kept stop ds :=
  List.mem_filter.mpr ⟨mem,decide_eq_true (lo.trans hb)⟩

theorem shortened {ds : List Band} {P lo hi stop : ℕ} (ranges : EarlyLoops ds P lo hi)
    (le : stop ≤ hi) : EarlyLoops (kept stop ds) P lo stop := by
  intro a x c b A B C cut j k l u ha hx hc eq hj hq
  obtain ⟨d,mem,left,h⟩ := ranges a x c b A B C cut j k l (u.trans le) ha hx hc eq hj hq
  exact ⟨d,retain mem left u,left,h⟩

theorem reduced_loops :
    EarlyLoops (kept 2147899 bandsOdd1) 1 1 2147899 ∧
    EarlyLoops (kept 671575 bandsA1) 2 1 671575 ∧
    EarlyLoops (kept 2326009 bandsB1) 1 1 2326009 ∧
    EarlyLoops (kept 2326009 bandsB2) 1 2 2326009 ∧
    EarlyLoops (kept 6244174 bandsC1) 2 2 6244174 ∧
    EarlyLoops (kept 6244174 bandsC2) 2 1 6244174 := by
  obtain ⟨odd,_,a,b1,b2,c1,c2⟩ := earlier_loops
  exact ⟨shortened odd (by decide), shortened a (by decide),
    shortened b1 (by decide), shortened b2 (by decide),
    shortened c1 (by decide), shortened c2 (by decide)⟩

theorem reduced_half :
  ∀ a x c b A B C cut j k : ℕ, 3 ≤ b → b ≤ 2147899 →
    0<a → Odd x → x ≤ a → a ≤ c → 4*a*c=b+x*x → 0<j → norm A B C j k ≤ cut →
    ∃ d ∈ kept 2147899 bandsOdd2, d.lo ≤ b ∧ b ≤ d.hi ∧
      Visits 1 1 (fun i => i ≤ d.maxM ∧ 3*i*i ≤ d.hi) a ∧
      Visits 1 2 (fun i => i ≤ a) x ∧
      Visits (max a ((d.lo+x*x+4*a-1)/(4*a))) 1 (fun i => 4*a*i-x*x ≤ d.hi) c ∧
      ShortLoop A B C cut j k d := by
  intro a x c b A B C cut j k l u ha odd hx hc eq hj hq
  obtain ⟨d,mem,left,h⟩ := halves a x c b A B C cut j k l (by omega) ha odd hx hc eq hj hq
  exact ⟨d,retain mem left u,left,h⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem counts :
    tally 2147899 (bandsOdd1 ++ bandsOdd2) = (418,380) ∧
    tally 671575 bandsA1 = (133,121) ∧
    tally 2326009 (bandsB1 ++ bandsB2) = (540,516) ∧
    tally 6244174 (bandsC1 ++ bandsC2) = (1870,1722) := by decide +kernel

#print axioms reduced_loops
#print axioms reduced_half
#print axioms counts
end E137Cert.Lattice
