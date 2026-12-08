import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0519Block0000
import Cloud.Route.Crop.Target0519
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0519Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((519,37,0,0),[(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(464581970072315,6547363402460724),(-10878787173485114,-5439393586742557),(0,6784874599896959)]),((519,37,1,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,7343155221224613),(-5439393586742557,0),(0,7641753244006502)]),((519,37,2,0),[(9432317002704587,14148475504056880),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(120130097324391,5584145763949708),(-10878787173485114,-5439393586742557),(0,3211116974630991)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0519.rows batchQueries = true := by native_decide
theorem linksP519L37S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S0O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP519L37S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S1O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP519L37S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S2O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP519L37S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P519L37S3O0.localLedger k = some b → Target0519.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P519L37S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0519Block0000
