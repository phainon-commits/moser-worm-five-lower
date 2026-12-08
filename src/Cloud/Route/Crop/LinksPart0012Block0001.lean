import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0012Block0001
import Cloud.Route.Crop.Target0012
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0012Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((12,633,2,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(4414019067614424,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((12,633,4,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16369454782417238),(5919981710178516,6458161865649291),(-21753364021750591,-16318180760227671),(5415309056511319,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((12,633,5,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(5077261662721486,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((12,633,6,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(4744769188856037,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((12,633,7,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(4413436842254598,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((12,739,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-17253052382396045),(8072702332061613,8610882487532388),(-20873607091534006,-16318180760227671),(6881761799688475,8610882487532388),(-8159090380113836,-5439393586742557),(-1691040411122690,0)]),((12,739,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(6276896664391241,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((12,739,2,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(5874215049901267,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((12,739,3,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(5497108837263175,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((12,739,4,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16486329317642995),(6996342021120065,7534522176590839),(-21639585801340643,-16318180760227671),(6126425275945299,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((12,739,5,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16430902616309021),(6458161865649291,6996342021120065),(-21692202977083078,-16318180760227671),(5766422653828050,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((12,739,6,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(5960000336179361,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((12,739,7,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4706750881665685,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0012.rows batchQueries = true := by native_decide
theorem linksP12L633S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S2O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP12L633S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S4O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP12L633S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S5O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP12L633S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S6O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP12L633S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S7O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP12L633S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S9O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S9O0.localLedger at h
  simp at h
theorem linksP12L633S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L633S15O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L633S15O0.localLedger at h
  simp at h
theorem linksP12L739S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S0O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP12L739S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S1O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP12L739S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S2O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP12L739S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S3O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP12L739S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S4O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP12L739S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S5O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP12L739S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S6O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP12L739S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S7O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP12L739S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S8O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S8O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0012Block0001
