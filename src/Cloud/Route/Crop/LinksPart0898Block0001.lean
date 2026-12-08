import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0001
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,651,11,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-11295763573480331),(-8299490638929066,-6458161865649292),(-21412695893265598,-16318180760227671),(-12732165417639910,-8610882487532389),(-5439393586742557,0),(0,2010683574819296)]),((898,654,2,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,4,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8115375559826816,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2043278106906412)]),((898,654,6,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8291914503491918,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5164245987364371),(-10878787173485114,-5439393586742557),(0,1883181985624824)]),((898,654,7,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8446108387245859,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8446108387245859,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,13,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8318505196843794,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((898,654,14,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8558341692839634,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4330618887698986),(-5439393586742557,0),(0,2152720621883097)]),((898,654,17,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8059916432575525,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4945755112450387),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,18,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-7341438088758689,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5581455133388331),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,654,19,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4472965061841211),(-5439393586742557,0),(0,2152720621883097)]),((898,654,20,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5006820320517829),(-5439393586742557,0),(0,2152720621883097)]),((898,654,21,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8496383691182062,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-6035814292594486),(-5439393586742557,0),(0,2152720621883097)]),((898,654,22,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4708574659370785),(-5439393586742557,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L651S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L654S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L654S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L654S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L654S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L654S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L654S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L654S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L654S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S13O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L654S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S14O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L654S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S17O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L654S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S18O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L654S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S19O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L654S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S20O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L654S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S21O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP898L654S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S22O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0001
