import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0010
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11555,20,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-10659885570285114,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,11555,21,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(-10505545409615276,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11555,22,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(13598483966856391,14278408165199210),(-10505565585741606,-8610882487532389),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11558,3,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10494527082910936,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11558,4,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-10532430097950827,-8610882487532389),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)]),((880,11568,6,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10604579925709123,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]),((880,11568,7,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10660126963225141,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((880,11568,16,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,3537118876014220),(15747446424922440,16318180760227669),(-8899207259132290,-8674590047573201),(10878787173485113,11763195421396847),(-10360113008720407,-9687242798473938),(4079545190056917,5196476628601596),(-2152720621883098,-1442830102123702)]),((880,11568,17,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-10715671118437397,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11568,23,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10687846078499651,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((880,11568,24,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10632307687894918,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11555S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11555S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S21O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11555S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11555S22O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11555S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11558S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11558S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11558S1O0.localLedger at h
  simp at h
theorem linksP880L11558S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11558S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11558S2O0.localLedger at h
  simp at h
theorem linksP880L11558S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11558S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11558S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11558S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11558S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11558S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11568S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S4O0.localLedger at h
  simp at h
theorem linksP880L11568S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S5O0.localLedger at h
  simp at h
theorem linksP880L11568S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11568S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11568S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S15O0.localLedger at h
  simp at h
theorem linksP880L11568S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11568S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11568S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S23O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11568S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11568S24O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11568S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0010
