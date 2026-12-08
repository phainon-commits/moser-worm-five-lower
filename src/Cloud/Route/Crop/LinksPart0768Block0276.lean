import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0276
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0276
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34899,2,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6297814263364512,-4305441243766195),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,34899,3,0),[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5946836854900513,-4305441243766195),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,34899,4,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6209098394736896,-4305441243766195),(-11558711371827934,-10878787173485114),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,34945,15,0),[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-69516122696210)]),((768,34982,1,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9897235200747088,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34982,2,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9897235200747088,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34982,7,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2663095913542456)]),((768,34982,8,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10403085275500865,-8610882487532389),(-9518938776799475,-8159090380113836),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,35058,2,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10685468898472340,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,35058,3,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10685468898472340,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,35069,1,0),[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9281026758996403,-8610882487532389),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-226666529533527)]),((768,35078,10,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10489698503534455,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,35078,12,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9388683686792829,-8610882487532389),(-6799241983428197,-5439393586742557),(-10221239290034870,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-63322772488650)]),((768,35078,14,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10489698503534455,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]),((768,35078,16,0),[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-9388682966216889,-8610882487532389),(-6799241983428197,-5439393586742557),(-10221237848882989,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-42020385963217)]),((768,35079,4,0),[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10541513678255248,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34899S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34899S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34899S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34899S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34899S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34899S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34899S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34899S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34899S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34945S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34945S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34945S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34982S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34982S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34982S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34982S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34982S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34982S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34982S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34982S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34982S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34982S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34982S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34982S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35058S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35058S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35058S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35058S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35058S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35058S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35069S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35069S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35069S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35078S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35078S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35078S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35078S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35078S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35078S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35078S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35078S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35078S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35078S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35078S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35078S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35079S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35079S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35079S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0276
