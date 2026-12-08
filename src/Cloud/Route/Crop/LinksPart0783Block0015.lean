import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0015
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1810,21,0),[(7074237752028440,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16860450904736037),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((783,1811,4,0),[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(613820453084267,2152720621883097)]),((783,1812,1,0),[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16838995756111244),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1812,3,0),[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16838991432655602),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1812,4,0),[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,15871079962468956),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((783,1812,6,0),[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16838995756111244),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((783,1816,0,0),[(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(11839963420357033,12378143575827807),(-16123887545967563,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1816,1,0),[(2358079250676146,4716158501352293),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-15327834878713255),(11839963420357033,12378143575827807),(-14576285702112714,-13598483966856393),(14525252352287231,15069044353181679),(-4320919214965542,-2719696793371279),(3719195070192420,4305441243766194)]),((783,1816,2,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16983288926444374),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1816,4,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16838997917839066),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1816,6,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16156265184696625,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1816,7,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16983283161836851),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1816,9,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16838992153231542),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1816,10,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16003201884593139),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((783,1816,11,0),[(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-16156271669880089,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1810S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1810S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1810S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1811S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1811S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1811S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1812S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1812S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1812S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1812S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1812S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1812S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1812S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1812S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1812S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1812S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1812S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1812S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1812S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1812S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1812S7O0.localLedger at h
  simp at h
theorem linksP783L1816S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1816S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1816S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1816S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1816S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1816S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1816S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1816S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1816S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1816S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1816S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0015
