import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0050
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0050
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,10687,9,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8072702332061613,8610882487532388),(-8159090380113836,-6799241983428197),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(299470640245688,2152720621883097)]),((270,10687,10,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(8072702332061613,8610882487532388),(-6799241983428197,-5439393586742557),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(299303466627520,2152720621883097)]),((270,10689,1,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(129067400712915,2152720621883097)]),((270,10689,2,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(9687242798473936,10763603109415485),(-1359848396685640,0),(87790649120169,2152720621883097)]),((270,10833,0,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(9727076909039105,10611356628042660),(-5439393586742557,-4079545190056918),(8610882487532388,9617052216697532),(-1359848396685640,0),(9890571314450460,10763603109415485),(-2719696793371279,-1359848396685640),(956721646408496,2152720621883097)]),((270,11143,2,0),[(0,2358079250676146),(119377762065479929,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10575177545037887),(-12238635570170754,-10878787173485114),(9705730615376248,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6105676291742079)]),((270,11143,3,0),[(0,2358079250676146),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,5915875868470236)]),((270,11315,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-10878787173485114,-8159090380113836),(10763603109415485,12439280120913348),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((270,11315,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(-10878787173485114,-8159090380113836),(10763603109415485,12907357604872444),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,11317,1,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12332839525304283),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((270,11317,2,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12914599393073255),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,11317,3,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12332839525304283),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]),((270,11317,4,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12914599393073255),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,11317,5,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12914599393073255),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]),((270,12351,5,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]),((270,12351,7,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L10687S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10687S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10687S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L10687S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10687S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10687S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L10689S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10689S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10689S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L10689S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10689S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10689S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L10833S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10833S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10833S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L11143S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11143S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11143S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L11143S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11143S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11143S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L11315S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11315S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11315S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L11315S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11315S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11315S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L11317S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11317S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11317S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L11317S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11317S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11317S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L11317S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11317S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11317S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L11317S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11317S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11317S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L11317S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L11317S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L11317S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L12351S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12351S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12351S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L12351S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L12351S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L12351S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0050
