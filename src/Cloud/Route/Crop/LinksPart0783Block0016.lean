import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0016
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1816,12,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16983288926444374),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1816,13,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16156230597051487,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6333575726709595)]),((783,1816,14,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16983250015343593),(-2719696793371279,0),(4305441243766194,6148535428099898)]),((783,1816,16,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16838997917839066),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1816,18,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16838961168466106),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((783,1819,0,0),[(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(11839963420357033,12916323731298582),(-16998104958570491,-16318180760227671),(15069044353181679,16802232692209034),(-5439393586742557,-2719696793371279),(2152720621883097,4188815307239868)]),((783,1825,5,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7280783608977264)]),((783,1831,0,0),[(2358079250676146,4716158501352293),(435065621749749076,436834181187756186),(3537118876014220,7074237752028440),(-16318180760227671,-15092060989869274),(10763603109415485,11301783264886259),(-14798592026631006,-13598483966856393),(13881677877472822,14556325748564208),(-5439393586742557,-4079545190056918),(1488076506571997,2152720621883097)]),((783,1831,1,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10763603109415485,11757159877320230),(-16318180760227671,-14958332363542032),(13820187529600556,15069044353181679),(-5327965885050127,-2719696793371279),(3351449139019854,4305441243766194)]),((783,1831,2,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2337929535262842,4305441243766194)]),((783,1831,5,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2433784870307736,4305441243766194)]),((783,1831,6,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(385379145009586,2152720621883097)]),((783,1831,9,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(490507571831221,2152720621883097)]),((783,1831,10,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-1359848396685640,0),(525036850318256,2152720621883097)]),((783,1831,11,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(34668349643527,2152720621883097)]),((783,1831,12,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(78855507459466,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1816S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1816S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1816S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1816S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1816S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1819S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1819S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1819S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1825S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1825S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1825S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1831S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1831S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1831S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1831S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1831S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1831S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1831S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1831S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1831S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1831S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1831S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0016
