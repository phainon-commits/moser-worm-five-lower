import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0062
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0062
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,18055,0,0),[(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(9345062181090088,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,18055,5,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(11102183729401199,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12868128009526315),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,18055,7,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-20787392341995446,-19037877553598949),(12027315326583467,12916323731298582),(-16318180760227671,-14409160362532725),(10775811106997391,11800624297467968),(-8159090380113836,-5439393586742557),(876507132725474,4305441243766194)]),((270,18296,0,0),[(9432317002704587,14148475504056880),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,9149062643003162),(-16318180760227671,-14958332363542032),(8610882487532388,10554171315223950),(-6119317785085377,-5439393586742557),(2152720621883097,3229080932824645)]),((270,18394,0,0),[(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(-17678029156913310,-16318180760227671),(10763603109415485,11032693187150872),(-14958332363542032,-13598483966856393),(8990087737884805,10763603109415485),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]),((270,18412,0,0),[(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(6788298056189700,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,18412,4,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10702087541385307),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,18420,7,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9075230991000020,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10581616611641116),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((270,18429,0,0),[(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8882301106419111,10763603109415485),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,18429,9,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-18596780954863445,-16318180760227671),(11720997773752295,12916323731298582),(-13598483966856393,-10980567083911805),(10763603109415485,12160379041461727),(-8159090380113836,-5439393586742557),(526553662672754,4305441243766194)]),((270,18644,0,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11699045427728641),(-15983971153896297,-13598483966856393),(9597959836581242,10763603109415485),(-6799241983428197,-5439393586742557),(1158799963128461,2152720621883097)]),((270,18644,1,0),[(11790396253380733,12969435878718806),(120262041784483484,123799160660497704),(9727076909039105,10611356628042660),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(9057886728115091,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]),((270,18800,2,0),[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(9565506537378440,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((270,18806,1,0),[(16506554754733027,17096074567402063),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10747246035568876),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((270,18806,4,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9703861441386905),(-19037877553598949,-16318180760227671),(6636877669230279,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L18055S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18055S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18055S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L18055S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18055S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18055S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L18055S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18055S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18055S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L18296S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18296S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18296S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L18394S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18394S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18394S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L18412S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18412S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18412S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L18412S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18412S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18412S3O0.localLedger at h
  simp at h
theorem linksP270L18412S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18412S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18412S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L18420S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18420S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18420S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L18429S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18429S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18429S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L18429S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18429S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18429S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L18644S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18644S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18644S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L18644S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18644S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18644S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L18800S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18800S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18800S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L18806S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18806S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18806S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L18806S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L18806S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L18806S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0062
