import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0008
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2134,3,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6295936442463883,-4305441243766195),(-21757574346970227,-16318180760227671),(-11066600248313390,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2134,4,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2134,5,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11356418053261758,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2134,8,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12096821361216513,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2134,9,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11482315640412944,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2134,11,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6112732171350273,-4305441243766195),(-21757574346970227,-16318180760227671),(-10897060258757192,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2134,12,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12031412521380465,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2134,13,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12085326013239643,-8610882487532389),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2134,14,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-16318180760227671,-11277612265542177),(-6368163371847801,-4305441243766195),(-21599180946635756,-16318180760227671),(-12396820183626499,-8610882487532389),(-5439393586742557,0),(2152720621883097,4115008875394639)]),((898,2134,15,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6269577053988869,-4305441243766195),(-21757574346970227,-16318180760227671),(-11226524872521168,-8610882487532389),(-5439393586742557,0),(2152720621883097,3934551439765755)]),((898,2138,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-6397619795714564),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2138,1,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5408644449638751),(-5439393586742557,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2134S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S2O0.localLedger at h
  simp at h
theorem linksP898L2134S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2134S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2134S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2134S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S6O0.localLedger at h
  simp at h
theorem linksP898L2134S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S7O0.localLedger at h
  simp at h
theorem linksP898L2134S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2134S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2134S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2134S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S12O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2134S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2134S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S14O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2134S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S15O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2134S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S18O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S18O0.localLedger at h
  simp at h
theorem linksP898L2138S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2138S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2138S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2138S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2138S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2138S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0008
