import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0003
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,1140,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-10878787173485114,-5439393586742557),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4692647769360582),(-5439393586742557,0),(0,1076360310941548)]),((898,1140,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7389149583499023,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,1076360310941548)]),((898,1140,6,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7424805842756810,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4376221256661829),(-10878787173485114,-5439393586742557),(0,1076360310941548)]),((898,1140,8,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(222838489188895868,224607048626902978),(-5439393586742557,0),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-5265548155942592),(-5439393586742557,0),(0,1076360310941548)]),((898,1181,0,0),[(70742377520284405,75458536021636699),(367860363105478894,374934600857507334),(223722768907899423,224607048626902978),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-13794301559518372,-10878787173485114),(-11716720434970205,-10049902904659305),(-5439393586742557,-1612499795349168),(0,538180155470774)]),((898,1212,0,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-11689252800698887,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((898,1212,1,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-12074155645011883,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((898,1212,2,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-5919981710178518),(-21757574346970227,-16318180760227671),(-11865699510643621,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1784009118950424)]),((898,1212,3,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(219301370312881648,222838489188895868),(-16829213217144655,-16318180760227671),(-6458161865649292,-6174439412580592),(-15264174156108568,-14785818376935901),(-8778311189583276,-8610882487532389),(-6967008815739106,-5760062130002322),(0,191553584534786)]),((898,1212,4,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11982129450514164,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1212,5,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12331961143232960,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1212,6,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11660367072976903,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,1216,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-5236927600166668,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1648274229061178),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1216,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-5218052113408433,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1699249212235489),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,1216,11,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-6011019274486036,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-1282168328728916),(-5439393586742557,0),(0,2152720621883097)]),((898,1216,15,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,-425572150388002),(-5439393586742557,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L1140S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1140S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1140S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L1140S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1140S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1140S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L1140S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1140S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1140S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L1140S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1140S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1140S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L1181S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1181S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1181S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L1212S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L1212S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L1212S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L1212S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L1212S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L1212S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L1212S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1212S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1212S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L1216S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L1216S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L1216S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP898L1216S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L1216S15O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L1216S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0003
