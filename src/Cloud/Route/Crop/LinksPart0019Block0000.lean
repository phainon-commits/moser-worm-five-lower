import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0019Block0000
import Cloud.Route.Crop.Target0019
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0019Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((19,95,3,0),[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,-375488519651940),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]),((19,102,3,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-2906868195324648,0),(-10878787173485114,-6227927764634946),(-3229080932824647,-2690900777353873),(0,2719696793371278),(0,3183993775659174)]),((19,102,4,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-3523027637911387,0),(-10878787173485114,-5439393586742557),(-3767261088295421,-3229080932824647),(0,2719696793371278),(0,3617706272445641)]),((19,102,5,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-4065096741732388,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-3767261088295421),(0,2719696793371278),(0,3983918818017079)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0019.rows batchQueries = true := by native_decide
theorem linksP19L95S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P19L95S3O0.localLedger k = some b → Target0019.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P19L95S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP19L102S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P19L102S3O0.localLedger k = some b → Target0019.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P19L102S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP19L102S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P19L102S4O0.localLedger k = some b → Target0019.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P19L102S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP19L102S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P19L102S5O0.localLedger k = some b → Target0019.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P19L102S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0019Block0000
