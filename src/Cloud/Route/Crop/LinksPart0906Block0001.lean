import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0906Block0001
import Cloud.Route.Crop.Target0906
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0906Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((906,136,6,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-6840199700023340,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((906,136,7,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8582311651496350,0),(-5439393586742557,0),(0,8610882487532388)]),((906,136,8,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-7558566354569416,0),(-5439393586742557,0),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0906.rows batchQueries = true := by native_decide
theorem linksP906L136S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S6O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP906L136S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S7O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP906L136S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S8O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0906Block0001
