import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0262Block0001
import Cloud.Route.Crop.Target0262
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0262Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((262,132,1,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-10878787173485114,-5439393586742557),(0,3285221004339596),(-5439393586742557,0),(0,4305441243766194)]),((262,132,2,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(0,2905703744604995),(-5439393586742557,0),(0,4305441243766194)]),((262,132,3,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-538180155470775,0),(-10878787173485114,-5439393586742557),(0,4251970906110350),(-5439393586742557,0),(0,4305441243766194)]),((262,132,4,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1076360310941549,-538180155470775),(-10878787173485114,-5439393586742557),(0,3887118807914348),(-5439393586742557,0),(0,4305441243766194)]),((262,132,5,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(0,3521316990628926),(-5439393586742557,0),(0,4305441243766194)]),((262,132,6,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(0,3156336629915537),(-5439393586742557,0),(0,4305441243766194)]),((262,139,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147001726571539),(-5439393586742557,0),(0,2893530334668227)]),((262,139,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785034093864875),(-5439393586742557,0),(0,2782807356245487)]),((262,139,2,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-13598483966856393,-10878787173485114),(0,4147005329451241),(-5439393586742557,0),(0,4305441243766194)]),((262,139,3,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-1076360310941549,-538180155470775),(-13598483966856393,-10878787173485114),(0,3785036976168637),(-5439393586742557,0),(0,4305441243766194)]),((262,140,0,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-15920392576948812,-10878787173485114),(594097569020146,4305441243766194),(-5439393586742557,0),(0,2856189368861832)]),((262,140,1,0),[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-16012335184637447,-10878787173485114),(635403143650508,4305441243766194),(-5439393586742557,0),(0,3062687698400084)]),((262,140,2,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-15920408429619501,-10878787173485114),(594087480956981,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]),((262,140,3,0),[(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-538180155470775,0),(-16012371213434466,-10878787173485114),(635382246948237,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]),((262,142,0,0),[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-269090077735388,0),(-10878787173485114,-10198862975142295),(0,3019739210625658),(-2719696793371279,0),(0,2271374259105652)]),((262,142,1,0),[(14148475504056880,16506554754733027),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-269090077735388,0),(-10878787173485114,-10198862975142295),(0,3020224878809474),(-5439393586742557,-2719696793371279),(0,3326055322304949)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0262.rows batchQueries = true := by native_decide
theorem linksP262L132S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP262L132S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP262L132S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP262L132S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S4O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP262L132S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S5O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP262L132S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L132S6O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L132S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP262L139S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L139S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L139S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP262L139S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L139S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L139S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP262L139S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L139S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L139S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP262L139S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L139S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L139S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP262L140S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L140S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L140S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP262L140S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L140S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L140S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP262L140S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L140S2O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L140S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP262L140S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L140S3O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L140S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP262L142S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L142S0O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L142S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP262L142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P262L142S1O0.localLedger k = some b → Target0262.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P262L142S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0262Block0001
