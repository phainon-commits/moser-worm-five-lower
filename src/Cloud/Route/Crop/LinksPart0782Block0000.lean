import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0782Block0000
import Cloud.Route.Crop.Target0782
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0782Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((782,1152,0,0),[(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(1196788006129316,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1152,10,0),[(9432317002704587,14148475504056880),(353711887601422013,367860363105478894),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3422513058835999,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14389597446327369),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1216,0,0),[(16506554754733027,17685594380071100),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19321647204391741),(6996342021120065,7534522176590839),(-19110179062592695,-16840403040922804),(7226793736068405,8227584365838618),(-8159090380113836,-5439393586742557),(0,3743092250679159)]),((782,1216,1,0),[(16506554754733027,17685594380071100),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-19268529948946684,-16464363280676473),(6787327440398009,8019750809082843),(-8159090380113836,-5439393586742557),(0,3758685514028967)]),((782,1246,0,0),[(9432317002704587,11790396253380733),(367860363105478894,382008838609535774),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,7378778333989144),(-21757574346970227,-16318180760227671),(3738964791692665,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,2,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,7614260389577271),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,3,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8373615565339942),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,5,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8064590808700765),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,6,0),[(9432317002704587,14148475504056880),(367860363105478894,382008838609535774),(0,7074237752028440),(-5439393586742557,0),(0,8530632665628289),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,7,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,7560821036686863),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1246,8,0),[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,7430714565467921),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0782.rows batchQueries = true := by native_decide
theorem linksP782L1152S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1152S0O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1152S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP782L1152S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1152S9O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1152S9O0.localLedger at h
  simp at h
theorem linksP782L1152S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1152S10O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1152S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP782L1152S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1152S11O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1152S11O0.localLedger at h
  simp at h
theorem linksP782L1152S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1152S12O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1152S12O0.localLedger at h
  simp at h
theorem linksP782L1216S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1216S0O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1216S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP782L1216S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1216S1O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1216S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP782L1216S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1216S2O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1216S2O0.localLedger at h
  simp at h
theorem linksP782L1216S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1216S3O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1216S3O0.localLedger at h
  simp at h
theorem linksP782L1246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S0O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP782L1246S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S2O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP782L1246S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S3O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP782L1246S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S5O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP782L1246S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S6O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP782L1246S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S7O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP782L1246S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1246S8O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1246S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0782Block0000
