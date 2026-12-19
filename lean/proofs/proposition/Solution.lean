-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229535Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardin229535_tail_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
    Hardin229535Target.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [Hardin229535Target.tailDefects, DefectTransfer.tailDefects,
      Hardin229535Target.bondDefects, DefectTransfer.bondDefects, ih]

private theorem hardin229535_defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Fin k → Fin q)) :
    Hardin229535Target.defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r ts =>
    simp only [Hardin229535Target.defects, DefectTransfer.defects,
      Hardin229535Target.bondDefects, DefectTransfer.bondDefects, hardin229535_tail_eq]

private theorem hardin229535_count_eq (n : ℕ) :
    Hardin229535Target.a n = HardinA229535Strip.a n := by
  unfold Hardin229535Target.a HardinA229535Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goals by subsingletons.
  congr 2
  simp only [hardin229535_defects_eq,
    Hardin229535Target.horizontal, HardinA229535Strip.horizontal,
    Hardin229535Target.between, HardinA229535Strip.between,
    Hardin229535Target.Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin229535_count_eq] using HardinA229535Strip.result n
