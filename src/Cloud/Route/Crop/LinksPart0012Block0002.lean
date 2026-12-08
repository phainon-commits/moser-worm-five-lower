import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0012Block0002
import Cloud.Route.Crop.Target0012
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0012Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((12,739,10,0),[(16506554754733027,18864634005409174),(0,7074237752028440),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4877251398950409,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((12,739,11,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(5961873113048406,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((12,739,13,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(5176069197394114,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),((12,739,15,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4580846809331035,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]),((12,739,17,0),[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4930004763545576,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0012.rows batchQueries = true := by native_decide
theorem linksP12L739S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S9O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S9O0.localLedger at h
  simp at h
theorem linksP12L739S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S10O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP12L739S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S11O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP12L739S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S13O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP12L739S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S15O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP12L739S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S17O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP12L739S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P12L739S18O0.localLedger k = some b → Target0012.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P12L739S18O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0012Block0002
