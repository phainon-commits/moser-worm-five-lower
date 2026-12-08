import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0009
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11528,3,0),[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11520711529396053,12238635570170752),(-8886569077713978,-8610882487532389),(10878787173485113,11982316079682723),(-11384880082330799,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1124748426489897)]),((880,11555,1,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10505545409615276,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,11555,3,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9886342974832315,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]),((880,11555,4,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9941918114810007,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((880,11555,7,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10583212687349056,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((880,11555,8,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14278408165199210),(-10473077698893666,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11555,9,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14278408165199210),(-10318333295121276,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11555,10,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10505545409615276,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11555,11,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10505568468045368,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11555,15,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-9997490372483938,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11555,16,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10053084247436080,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,11555,19,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10621541562769711,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11528S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11528S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11528S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11555S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11555S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11555S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11555S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S5O0.localLedger at h
  simp at h
theorem linksP880L11555S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S6O0.localLedger at h
  simp at h
theorem linksP880L11555S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11555S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11555S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11555S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11555S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11555S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11555S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11555S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S17O0.localLedger at h
  simp at h
theorem linksP880L11555S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S18O0.localLedger at h
  simp at h
theorem linksP880L11555S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0009
