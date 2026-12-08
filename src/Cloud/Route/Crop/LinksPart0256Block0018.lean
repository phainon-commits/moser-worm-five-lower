import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0018
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,8621,5,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-14042629322395641,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((256,8621,7,0),[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-14099917271383614,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((256,8688,0,0),[(61310060517579817,63668139768255964),(152096111668611465,155633230544625685),(7074237752028440,7958517471031995),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12593103628633934,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324)]),((256,8702,0,0),[(65436699206263074,66026219018932111),(152096111668611465,155633230544625685),(7074237752028440,7516377611530217),(-19717801751941769,-19037877553598949),(-7534522176590841,-6458161865649292),(-17678029156913310,-16318180760227671),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-2152720621883098,-1141256100708046)]),((256,8715,0,0),[(63668139768255964,66026219018932111),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4997090383594887),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,8715,5,0),[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5480747439960923),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,8829,0,0),[(58951981266903670,61310060517579817),(148558992792597245,155633230544625685),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-4305441243766195,-2477876912099545),(-16318180760227671,-13598483966856393),(-10674699170467431,-8610882487532389),(-3399620991714099,-2719696793371279),(-2152720621883098,-135155546833179)]),((256,8865,3,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8175612826138762,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,8951,0,0),[(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-15489760542307467,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]),((256,8951,2,0),[(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13159898575273110,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,7,0),[(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-15653009903904154,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,8,0),[(56593902016227524,66026219018932111),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-16068952277424927,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]),((256,8951,9,0),[(56593902016227524,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-13036079129133977,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L8621S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8621S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8621S4O0.localLedger at h
  simp at h
theorem linksP256L8621S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8621S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8621S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L8621S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8621S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8621S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L8688S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8688S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8688S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L8702S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8702S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8702S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L8715S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8715S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8715S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L8715S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8715S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8715S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L8829S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8829S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8829S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L8865S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8865S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8865S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L8951S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L8951S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S1O0.localLedger at h
  simp at h
theorem linksP256L8951S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L8951S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S3O0.localLedger at h
  simp at h
theorem linksP256L8951S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L8951S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S8O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L8951S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8951S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8951S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0018
