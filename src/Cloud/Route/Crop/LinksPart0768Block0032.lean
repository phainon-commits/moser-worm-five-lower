import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0032
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,18930,7,0),[(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-12111146410911253,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18955,0,0),[(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(7074237752028440,7958517471031995),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-10960522102402335,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18964,3,0),[(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-10952510739097199,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18964,4,0),[(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-261437200960588),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,19076,0,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-15011942312786324,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]),((768,19076,1,0),[(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530320320839535,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,2,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13356379458088209,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,7,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-16068952277424927,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,8,0),[(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530272762827470,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,9,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13322667312717564,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,13,0),[(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15530362834820018,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,14,0),[(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15383953332949994,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((768,19076,15,0),[(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17137164315632667,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L18930S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18930S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18930S5O0.localLedger at h
  simp at h
theorem linksP768L18930S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18930S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18930S6O0.localLedger at h
  simp at h
theorem linksP768L18930S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18930S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18930S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L18955S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18955S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18955S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L18964S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18964S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18964S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L18964S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18964S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18964S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L19076S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L19076S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L19076S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L19076S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L19076S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L19076S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L19076S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S10O0.localLedger at h
  simp at h
theorem linksP768L19076S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L19076S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L19076S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L19076S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L19076S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0032
