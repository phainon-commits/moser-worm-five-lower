import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0014
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1780,1,0),[(4716158501352293,5305678314021329),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(10629058070547791,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15338134430917066),(-5439393586742557,-4079545190056918),(2152720621883097,4096740834154144)]),((783,1781,0,0),[(4716158501352293,5305678314021329),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15298294462713442,-14958332363542032),(10629058070547791,10763603109415485),(-16300972686195473,-14958332363542032),(15069044353181679,15338134430917066),(-5439393586742557,-4079545190056918),(2152720621883097,3868263497282444)]),((783,1781,1,0),[(4716158501352293,5305678314021329),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15638256561884852,-15298294462713442),(10629058070547791,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15338134430917066),(-5439393586742557,-4079545190056918),(2152720621883097,4037707650238572)]),((783,1782,1,0),[(4716158501352293,5895198126690366),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,15338134430917066),(-5439393586742557,-2719696793371279),(2152720621883097,3932893394526942)]),((783,1805,0,0),[(7074237752028440,9432317002704587),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-16148199710641967),(10763603109415485,11839963420357033),(-16658142859399081,-16318180760227671),(15069044353181679,16679109322428307),(-5439393586742557,-4079545190056918),(2450740742760801,4305441243766194)]),((783,1805,1,0),[(7074237752028440,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-16998104958570491,-16318180760227671),(13300575174961475,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1805,2,0),[(7074237752028440,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-16998104958570491,-16318180760227671),(15069044353181679,16870196694329667),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1809,1,0),[(4716158501352293,5895198126690366),(431528502873734856,433297062311741966),(0,3537118876014220),(-14958332363542032,-14618370264370623),(10763603109415485,11839963420357033),(-16013940627832612,-13598483966856393),(13739997515499508,15069044353181679),(-5439393586742557,-2719696793371279),(2761424265214731,4305441243766194)]),((783,1809,6,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(13624100081248904,15069044353181679),(-5439393586742557,-2719696793371279),(669114568445212,2152720621883097)]),((783,1809,12,0),[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,15920406988467620),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((783,1810,1,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(0,3537118876014220),(-14958332363542032,-14618370264370623),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2662584304624786,4305441243766194)]),((783,1810,5,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16860491256988699),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1810,7,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(13130037908303792,15069044353181679),(-5439393586742557,-2719696793371279),(175052395500099,2152720621883097)]),((783,1810,12,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16860484771805235),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1810,13,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,15617857327228691),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((783,1810,19,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16860491256988699),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1780S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1780S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1780S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1781S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1781S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1781S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1781S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1781S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1782S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1782S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1782S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1805S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1805S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1805S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1805S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1805S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1805S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1805S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1805S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1805S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1809S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1809S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1809S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1809S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1809S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1809S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1809S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1809S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1809S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1810S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1810S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1810S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1810S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1810S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1810S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0014
