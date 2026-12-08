import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0007
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,2122,10,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5123760428154162,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-2010059556054926),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2122,13,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8362826381784643,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,15,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1218920496138065),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,16,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6101051635356725,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,17,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6305132432615004,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,20,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-790024328937093),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,22,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6389068000454144,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5000448988052995),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2122,24,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4352740569068630),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2122,25,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5835118761104109,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5667500547580902),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2122,27,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4383981859539714),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,28,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4485750240751360),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2122,30,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4646835712799089),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((898,2134,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-11176373507646710,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]),((898,2134,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-11616881756126894,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4278188341125110)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L2122S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S8O0.localLedger at h
  simp at h
theorem linksP898L2122S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L2122S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L2122S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S15O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L2122S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S16O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L2122S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S17O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L2122S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S20O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L2122S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S22O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L2122S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S23O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S23O0.localLedger at h
  simp at h
theorem linksP898L2122S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S24O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L2122S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S25O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L2122S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S27O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L2122S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S28O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L2122S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2122S30O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2122S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L2134S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L2134S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L2134S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L2134S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0007
