import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0000
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,649,0,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-7425555241734805,-6458161865649292),(-21757574346970227,-10878787173485114),(-14426654505213254,-8610882487532389),(-10878787173485114,-5439393586742557),(0,1076360310941548)]),((898,649,2,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,-1180357433536788),(-10878787173485114,0),(0,2152720621883097)]),((898,649,3,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-14079687822433407,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((898,649,5,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-2387586585042200),(-10878787173485114,0),(0,2152720621883097)]),((898,649,9,0),[(56593902016227524,75458536021636699),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-16878337761304072,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((898,649,10,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-16517832897756378,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((898,649,11,0),[(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,-4726242460852945),(-8610882487532389,-6458161865649292),(-17299845142812395,-10878787173485114),(-14555028711871525,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]),((898,649,12,0),[(56593902016227524,75458536021636699),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-10878787173485114,-3177469681094979),(-8610882487532389,-6458161865649292),(-18578951744370640,-10878787173485114),(-15460876255737363,-9045059035224459),(-10878787173485114,0),(0,2152720621883097)]),((898,651,2,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8362541754288193,-6458161865649292),(-16318180760227671,-10878787173485114),(-11525404640495745,-8610882487532389),(-10878787173485114,-5439393586742557),(0,1931183872469130)]),((898,651,3,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8370224534964517,-6458161865649292),(-16318180760227671,-10878787173485114),(-12553535362595827,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,651,4,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-15961189424965265),(-7299737638513000,-7131011179193489),(-17249621720343900,-16318180760227671),(-10415130422920245,-9650503513577758),(-6338083649792608,-5439393586742557),(0,603644479654232)]),((898,651,5,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8446108387245859,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((898,651,6,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12714388088614813,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,651,8,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-11336745609513463,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,651,9,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12364844626272169,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]),((898,651,10,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(222838489188895868,226375608064910089),(-16318180760227671,-12590430291895126),(-7903852654256300,-6458161865649292),(-20571640376230844,-16318180760227671),(-11459371061319387,-8610882487532389),(-5439393586742557,0),(0,1691503741452353)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L649S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L649S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L649S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L649S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L649S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L649S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L649S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S11O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L649S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L649S12O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L649S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L651S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L651S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L651S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L651S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S5O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L651S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S6O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L651S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S8O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L651S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S9O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP898L651S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L651S10O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L651S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0000
