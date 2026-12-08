import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0002
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,654,23,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-5980278784293514),(-5439393586742557,0),(0,2152720621883097)]),((898,725,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-15849371891689090,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((898,725,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-15836557889741325,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((898,725,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-15745427371137498,-10878787173485114),(-8610882487532389,-4380653519271102),(-5439393586742557,0),(0,2084547652739754)]),((898,760,6,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4422403689256678),(-5439393586742557,0),(0,2152720621883097)]),((898,760,7,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5259772019204511),(-5439393586742557,0),(0,2152720621883097)]),((898,773,2,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8333514793681895,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,773,3,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-16318180760227671,-12285559655552236),(-8243194923010994,-6458161865649292),(-21073184289164914,-16318180760227671),(-12916323731298583,-9425796950602063),(-9635743236015030,-5439393586742557),(0,1347499346363405)]),((898,773,5,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8248880987756527,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,773,8,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-16318180760227671,-11002510062448235),(-8093784942925232,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-9630888715904694),(-5439393586742557,0),(0,1879940114469058)]),((898,836,0,0),[(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(224607048626902978,226375608064910089),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-5439447629938085),(-8159090380113836,-5439393586742557),(0,1076360310941548)]),((898,1103,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4458609027381034),(-5439393586742557,0),(0,1076360310941548)]),((898,1117,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4692647769360582),(-5439393586742557,0),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L654S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L654S23O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L654S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L708S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L708S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L708S0O0.localLedger at h
  simp at h
theorem linksP898L725S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L725S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L725S0O0.localLedger at h
  simp at h
theorem linksP898L725S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L725S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L725S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L725S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L725S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L725S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L725S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L725S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L725S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L760S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L760S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L760S0O0.localLedger at h
  simp at h
theorem linksP898L760S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L760S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L760S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L760S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L760S7O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L760S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L773S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L773S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L773S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L773S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L773S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L773S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L773S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L773S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L773S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L773S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L773S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L773S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L836S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L836S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L836S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L1103S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1103S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1103S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L1117S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1117S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1117S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0002
