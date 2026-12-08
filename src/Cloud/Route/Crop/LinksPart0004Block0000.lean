import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0004Block0000
import Cloud.Route.Crop.Target0004
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0004Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((4,90,1,0),[(7074237752028440,9432317002704587),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(93032839086428,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((4,90,2,0),[(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-3275611403598698,0),(-21757574346970227,-16318180760227671),(4305441243766194,8114671557133065),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((4,90,5,0),[(4716158501352293,9432317002704587),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2519213471495343,0),(-16318180760227671,-10878787173485114),(4305441243766194,7425052279728420),(-10878787173485114,-5439393586742557),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0004.rows batchQueries = true := by native_decide
theorem linksP4L90S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P4L90S1O0.localLedger k = some b → Target0004.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P4L90S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP4L90S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P4L90S2O0.localLedger k = some b → Target0004.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P4L90S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP4L90S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P4L90S5O0.localLedger k = some b → Target0004.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P4L90S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0004Block0000
