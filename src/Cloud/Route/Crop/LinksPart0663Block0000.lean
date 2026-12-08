import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0663Block0000
import Cloud.Route.Crop.Target0663
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0663Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((663,203,0,0),[(11790396253380733,14148475504056880),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6749159973988000),(0,10878787173485113),(1765222263032855,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0663.rows batchQueries = true := by native_decide
theorem linksP663L203S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P663L203S0O0.localLedger k = some b → Target0663.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P663L203S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP663L203S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P663L203S1O0.localLedger k = some b → Target0663.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P663L203S1O0.localLedger at h
  simp at h
theorem linksP663L203S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P663L203S2O0.localLedger k = some b → Target0663.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P663L203S2O0.localLedger at h
  simp at h
theorem linksP663L203S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P663L203S3O0.localLedger k = some b → Target0663.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P663L203S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0663Block0000
