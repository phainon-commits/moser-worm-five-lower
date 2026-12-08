import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0011
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,2467,2,0),[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-5474979950134127),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((593,2467,3,0),[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-5474996523380756),(0,2719696793371278),(-4305441243766195,0)]),((593,2467,4,0),[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-5474982111861948),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((593,2474,0,0),[(61310060517579817,63668139768255964),(297117985585194491,311266461089251372),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(-3609694909140505,0),(-10736436675887247,-8610882487532389),(4099704562996923,10289256614775091),(-6160992744957175,-2869975427753168)]),((593,2474,2,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-9649197109397852,0),(-12156297699335419,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]),((593,2474,3,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,-2811031595254202),(0,10878787173485113),(-8610882487532389,0)]),((593,2482,0,0),[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060879418479766,-10878787173485114),(-8610882487532389,-320873186826833),(0,10878787173485113),(-8610882487532389,-439067096599425)]),((593,2482,1,0),[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-19060895991726395,-10878787173485114),(-8610882487532389,-320850848972681),(0,10878787173485113),(-8468054248086050,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L2467S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2467S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2467S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L2467S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2467S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2467S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L2467S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2467S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2467S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L2474S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2474S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2474S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L2474S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2474S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2474S1O0.localLedger at h
  simp at h
theorem linksP593L2474S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2474S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2474S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L2474S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2474S3O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2474S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L2474S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2474S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2474S4O0.localLedger at h
  simp at h
theorem linksP593L2482S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2482S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2482S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L2482S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2482S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2482S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L2482S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2482S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2482S2O0.localLedger at h
  simp at h
theorem linksP593L2482S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L2482S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L2482S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0011
