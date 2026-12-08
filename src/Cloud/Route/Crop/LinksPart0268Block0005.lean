import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0005
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,2265,6,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(1449535781824871,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((268,2265,7,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(1029205100827188,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2265,8,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(505484742752004,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((268,2265,10,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(251104862551490,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((268,2265,12,0),[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(554530023557980,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((268,2269,1,0),[(9432317002704587,18864634005409174),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-12238635570170754,-11558711371827934),(0,1076360310941548),(-13598483966856393,-10878787173485114),(902150268715752,4305441243766194),(-5439393586742557,-2719696793371279),(-6979794715225196,-4305441243766195)]),((268,2269,2,0),[(9432317002704587,18864634005409174),(139716195602561694,141484755040568805),(14148475504056880,21222713256085320),(-12238635570170754,-11558711371827934),(0,1076360310941548),(-16318180760227671,-13598483966856393),(215811773567653,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((268,2273,2,0),[(14148475504056880,18864634005409174),(139716195602561694,141484755040568805),(14148475504056880,21222713256085320),(-11558711371827934,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(428337000271237,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((268,2489,1,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(13022968970474,4305441243766194),(-2719696793371279,0),(-2152720621883098,0)]),((268,2489,2,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-8159090380113836,-5439393586742557),(635588331667185,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((268,2489,3,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-8159090380113836,-5439393586742557),(449921852565298,4305441243766194),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L2265S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L2265S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S7O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L2265S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S8O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L2265S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S10O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L2265S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2265S12O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2265S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L2269S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2269S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2269S0O0.localLedger at h
  simp at h
theorem linksP268L2269S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2269S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2269S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L2269S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2269S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2269S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L2273S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2273S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2273S0O0.localLedger at h
  simp at h
theorem linksP268L2273S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2273S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2273S1O0.localLedger at h
  simp at h
theorem linksP268L2273S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2273S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2273S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L2489S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2489S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2489S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L2489S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2489S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2489S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L2489S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2489S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2489S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP268L2852S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2852S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2852S0O0.localLedger at h
  simp at h
theorem linksP268L2852S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2852S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2852S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0005
