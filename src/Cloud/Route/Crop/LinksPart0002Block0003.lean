import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0003
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,671,1,0),[(56593902016227524,61310060517579817),(0,7074237752028440),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4006258833896658,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-488096524734712),(-5439393586742557,0),(0,2152720621883097)]),((2,671,3,0),[(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-1359739049286686),(-16318180760227671,-10878787173485114),(-7699294115149549,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]),((2,671,6,0),[(56593902016227524,61310060517579817),(14148475504056880,21222713256085320),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-3825581622605958,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-564822009714417),(-5439393586742557,0),(0,2152720621883097)]),((2,930,0,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-19037877553598949,-16628735299588272),(-8072702332061615,-7534522176590841),(-18754085564952003,-16318180760227671),(-10245509728858724,-8610882487532389),(-7215420165425459,-5439393586742557),(0,2006626011699020)]),((2,930,1,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-7534522176590841,-6996342021120067),(-21223551914675441,-16318180760227671),(-11030671611350139,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3006412158608343)]),((2,930,2,0),[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21345284572891236,-16318180760227671),(-11470862085840616,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2989866293865354)]),((2,930,4,0),[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12615014181253047,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((2,930,7,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-16318180760227671,-15657050893777800),(-8405140762731535,-8081273582872425),(-17416087012362500,-16318180760227671),(-10949151414063150,-9468829025185573),(-6269098591564457,-5439393586742557),(0,1453053633565804)]),((2,935,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-19037877553598949,-17149066068439911),(-6996342021120067,-6458161865649292),(-18324133753998375,-16318180760227671),(-8293651091508232,-6651462846839496),(-6841481604621274,-5439393586742557),(0,1950951432241555)]),((2,935,2,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-21441891468641945,-16318180760227671),(-8610882487532389,-5485393713624489),(-8159090380113836,-5439393586742557),(0,3152382829730676)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L671S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L671S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L671S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L671S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L671S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L671S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L671S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L671S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L671S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L858S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L858S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L858S0O0.localLedger at h
  simp at h
theorem linksP2L858S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L858S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L858S1O0.localLedger at h
  simp at h
theorem linksP2L858S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L858S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L858S2O0.localLedger at h
  simp at h
theorem linksP2L858S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L858S3O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L858S3O0.localLedger at h
  simp at h
theorem linksP2L930S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L930S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L930S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L930S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L930S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L930S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L930S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L930S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L930S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L930S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L930S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L930S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP2L930S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L930S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L930S6O0.localLedger at h
  simp at h
theorem linksP2L930S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L930S7O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L930S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP2L935S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP2L935S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S1O0.localLedger at h
  simp at h
theorem linksP2L935S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L935S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L935S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0003
