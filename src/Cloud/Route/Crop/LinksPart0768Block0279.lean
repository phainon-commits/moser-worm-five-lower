import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0279
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0279
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35321,2,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-61195632312650)]),((768,35321,3,0),[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-16886697162788)]),((768,35325,1,0),[(68384298269608258,70742377520284405),(344426950551884685,344869090411386463),(0,3537118876014220),(-10198862975142295,-9518938776799475),(-8341792409797002,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-33811584850416)]),((768,35325,7,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-143631681619861)]),((768,35325,10,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-58582823952835)]),((768,35326,2,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-167874738557981)]),((768,35326,10,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-13084938501347)]),((768,35327,3,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-414544456196437)]),((768,35327,5,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-377786436325810)]),((768,35329,4,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-535722270938140)]),((768,35329,6,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-501553280421295)]),((768,35334,0,0),[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8072702332061615,-7803612254326228),(-6799241983428197,-5439393586742557),(-9418152720738551,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-366596612547660)]),((768,35334,1,0),[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7803612254326228),(-6799241983428197,-5439393586742557),(-9418152720738551,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-453568687399558)]),((768,35334,2,0),[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-70382254976546)]),((768,35334,3,0),[(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-69943424228855)]),((768,35339,0,0),[(69268577988611812,69563337894946331),(343984810692382908,344869090411386463),(0,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10198862975142295),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-255022633939332)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35321S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35321S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35321S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35321S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35321S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35321S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35325S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35325S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35325S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35325S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35325S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35325S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35325S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35325S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35325S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35326S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35326S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35326S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35326S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35326S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35326S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35327S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35327S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35327S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35327S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35327S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35327S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35329S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35329S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35329S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35329S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35329S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35329S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35334S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35334S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35334S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35334S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35334S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35334S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35334S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35334S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35334S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35334S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35334S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35334S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35339S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35339S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35339S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0279
