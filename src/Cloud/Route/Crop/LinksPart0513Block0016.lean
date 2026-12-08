import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0016
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,5310,1,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-4059954711821841,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-1718571456076760),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5310,2,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-420927317876317),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5310,5,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-3549792710640835,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-1774260447053032),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5310,6,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-251196375695918),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5312,3,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-221025140496297),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5312,7,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-423411863718745),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5315,3,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-667765650284822),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,5472,0,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-6970394081507008,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5472,1,0),[(57772941641565597,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-13598483966856393),(-8339305341938783,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((513,5472,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-5150682586438612,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2561029213891492),(-2719696793371279,0),(-2043600204351761,0)]),((513,5472,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5928528461407356,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1757964622161354),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L5310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5310S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L5310S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5310S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5310S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L5310S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5310S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5310S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L5310S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5310S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5310S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L5312S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5312S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5312S0O0.localLedger at h
  simp at h
theorem linksP513L5312S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5312S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5312S1O0.localLedger at h
  simp at h
theorem linksP513L5312S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5312S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5312S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L5312S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5312S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5312S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L5315S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5315S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5315S0O0.localLedger at h
  simp at h
theorem linksP513L5315S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5315S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5315S1O0.localLedger at h
  simp at h
theorem linksP513L5315S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5315S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5315S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L5316S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5316S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5316S0O0.localLedger at h
  simp at h
theorem linksP513L5472S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5472S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5472S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L5472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5472S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L5472S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5472S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5472S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L5472S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L5472S4O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L5472S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0016
