import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0906Block0000
import Cloud.Route.Crop.Target0906
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0906Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((906,123,0,0),[(57772941641565597,58951981266903670),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(101364138109093,4305441243766194)]),((906,136,2,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-5394397942721513,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((906,136,3,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-6438495186508520,0),(-5439393586742557,0),(0,8610882487532388)]),((906,136,4,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-5480212772613163,0),(-5439393586742557,0),(0,8610882487532388)]),((906,136,5,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-6809297800820174,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0906.rows batchQueries = true := by native_decide
theorem linksP906L105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S0O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S0O0.localLedger at h
  simp at h
theorem linksP906L105S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S1O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S1O0.localLedger at h
  simp at h
theorem linksP906L105S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S2O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S2O0.localLedger at h
  simp at h
theorem linksP906L105S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S3O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S3O0.localLedger at h
  simp at h
theorem linksP906L105S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S6O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S6O0.localLedger at h
  simp at h
theorem linksP906L105S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S7O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S7O0.localLedger at h
  simp at h
theorem linksP906L105S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S8O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S8O0.localLedger at h
  simp at h
theorem linksP906L105S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S9O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S9O0.localLedger at h
  simp at h
theorem linksP906L105S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S10O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S10O0.localLedger at h
  simp at h
theorem linksP906L105S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S11O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S11O0.localLedger at h
  simp at h
theorem linksP906L105S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L105S12O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L105S12O0.localLedger at h
  simp at h
theorem linksP906L123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L123S0O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP906L136S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S2O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP906L136S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S3O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP906L136S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S4O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP906L136S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P906L136S5O0.localLedger k = some b → Target0906.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P906L136S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0906Block0000
