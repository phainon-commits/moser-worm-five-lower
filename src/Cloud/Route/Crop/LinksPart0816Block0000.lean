import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0816Block0000
import Cloud.Route.Crop.Target0816
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0816Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((816,1312,0,0),[(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1273362890737483,0),(-8610882487532389,-8341792409797002),(0,1307991608704290),(-9956332876209325,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-816508377049793)]),((816,1312,1,0),[(68973818082277294,69563337894946331),(339563412097365133,343100530973379353),(0,3537118876014220),(-1078188412102291,0),(-8610882487532389,-8341792409797002),(0,1111919292447386),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-2152720621883098,-863510825064793)]),((816,2084,0,0),[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12655362110458644,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((816,2084,1,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12655362110458644,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((816,2084,2,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-1359848396685640,0),(-12779118145915024,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((816,2087,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,12379916066049770),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-9119825274222273),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((816,2136,1,0),[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-12916323731298583,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2345907752074722)]),((816,2140,7,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-10763603109415486,-8816537743220396),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((816,2185,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-12541340335380848,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((816,2200,1,0),[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-12904593475565149,-10763603109415486),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((816,2201,0,0),[(70742377520284405,75458536021636699),(351943328163414903,353711887601422013),(7074237752028440,7958517471031995),(-2719696793371279,-1359848396685640),(-12711623959307518,-10763603109415486),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((816,2211,0,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-679924198342820,0),(-11301783264886261,-10763603109415486),(4079545190056917,4759469388399736),(-12495471353320065,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((816,2211,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-1359848396685640,0),(-11665786524624495,-10763603109415486),(4079545190056917,5439393586742556),(-12626003684919771,-10763603109415486),(2719696793371278,5123500300239685),(-4305441243766195,-2152720621883098)]),((816,2225,0,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11737157409791242,-11301783264886261),(2719696793371278,3399620991714097),(-12739338751126386,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((816,2239,1,0),[(72510936958291515,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-679924198342820,0),(-11301783264886261,-10763603109415486),(2719696793371278,3059658892542687),(-12916320128418881,-11839963420357035),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0816.rows batchQueries = true := by native_decide
theorem linksP816L1312S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L1312S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L1312S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP816L1312S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L1312S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L1312S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP816L1312S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L1312S2O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L1312S2O0.localLedger at h
  simp at h
theorem linksP816L2084S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2084S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2084S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP816L2084S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2084S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2084S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP816L2084S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2084S2O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2084S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP816L2087S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2087S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2087S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP816L2136S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2136S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2136S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP816L2140S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2140S7O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2140S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP816L2185S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2185S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2185S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP816L2200S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2200S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2200S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP816L2201S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2201S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2201S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP816L2211S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2211S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2211S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP816L2211S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2211S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2211S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP816L2225S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2225S0O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2225S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP816L2239S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P816L2239S1O0.localLedger k = some b → Target0816.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P816L2239S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0816Block0000
