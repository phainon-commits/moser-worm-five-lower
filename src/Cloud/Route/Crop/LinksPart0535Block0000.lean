import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0535Block0000
import Cloud.Route.Crop.Target0535
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0535Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((535,62,3,0),[(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8534530260889800)]),((535,62,4,0),[(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,7595426696223578)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0535.rows batchQueries = true := by native_decide
theorem linksP535L62S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P535L62S0O0.localLedger k = some b → Target0535.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P535L62S0O0.localLedger at h
  simp at h
theorem linksP535L62S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P535L62S3O0.localLedger k = some b → Target0535.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P535L62S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP535L62S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P535L62S4O0.localLedger k = some b → Target0535.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P535L62S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0535Block0000
