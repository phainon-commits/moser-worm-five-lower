import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0035
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,20232,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12206214877029253,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((880,20260,5,0),[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-8985004074625429),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((880,20291,2,0),[(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(16318180760227669,19037877553598947),(-12916323731298583,-9743609851410106),(5439393586742556,6799241983428195),(-2152720621883098,-269140157763243)]),((880,20519,0,0),[(73984736489964106,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(19717801751941766,20397725950284586),(-8610882487532389,-8072702332061615),(16318180760227669,16658142859399078),(-10511405853738380,-9687242798473938),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]),((880,20519,1,0),[(73984736489964106,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(19037877553598947,19717801751941766),(-8610882487532389,-8072702332061615),(16318180760227669,16658142859399078),(-10526403921361435,-9687242798473938),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]),((880,20526,0,0),[(73984736489964106,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,8842797190035550),(19717801751941766,20397725950284586),(-8610882487532389,-8072702332061615),(16318180760227669,16658142859399078),(-10600082090689276,-9687242798473938),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]),((880,20564,0,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8440737214186272,-6458161865649292),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]),((880,20788,0,0),[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(-11250079779436226,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-8610882487532389,-4305441243766195)]),((880,20788,1,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(-11291852287275953,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195)]),((880,20848,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-11232766501316733,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]),((880,20848,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-11232766501316733,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-9460034395833244),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]),((880,20849,0,0),[(74279496396298625,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-8610882487532389,-4358227034278678),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-2152720621883098,-1076360310941549)]),((880,20849,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-7975364772307360,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4511102264061725),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]),((880,20849,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-8540382058101621,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]),((880,20849,4,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-8045561839267229,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4441880856925129),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)]),((880,20857,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-8112099101025911,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4377178902086593),(8159090380113834,9518938776799473),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L20232S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20232S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20232S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L20260S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20260S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20260S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L20291S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20291S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20291S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L20519S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20519S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20519S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L20519S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20519S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20519S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L20526S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20526S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20526S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L20564S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20564S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20564S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L20788S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20788S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20788S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L20788S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20788S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20788S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L20848S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20848S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20848S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L20848S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20848S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20848S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L20849S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20849S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20849S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L20849S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20849S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20849S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L20849S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20849S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20849S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L20849S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20849S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20849S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L20857S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L20857S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L20857S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0035
