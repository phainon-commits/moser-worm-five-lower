import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0021
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12474,4,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4011681167848012,-2152720621883098)]),((880,12474,5,0),[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3633646853398712,-2152720621883098)]),((880,12484,0,0),[(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(13258521867684981,13598483966856391),(-9687242798473938,-9149062643003164),(13598483966856391,13938446066027800),(-10763603109415486,-10225422953944712),(4759469388399736,5439393586742556),(-3229080932824647,-2336571249615227)]),((880,12492,0,0),[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(15758453222411734,16318180760227669),(-9351014858933562,-9149062643003164),(13598483966856391,14491522192518078),(-10225422953944712,-10090877915077019),(2719696793371278,4079545190056917),(-3229080932824647,-2702598607169988)]),((880,12492,2,0),[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2459868278197586)]),((880,12492,6,0),[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4148685712544205,-2152720621883098)]),((880,12492,7,0),[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-3759942198468988,-2152720621883098)]),((880,12493,0,0),[(73100456770960552,75458536021636699),(348406209287400683,349290489006404238),(0,3537118876014220),(14610787598714013,14958332363542030),(-9273013233963445,-9149062643003164),(13598483966856391,14117141198086500),(-10225422953944712,-10090877915077019),(2719696793371278,4079545190056917),(-4305441243766195,-3866367661983305)]),((880,12493,5,0),[(70742377520284405,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9656348105030176,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,12494,0,0),[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(14518372293208490,14958332363542030),(-9304534828475337,-9149062643003164),(13598483966856391,14214546491979150),(-10225422953944712,-10090877915077019),(2719696793371278,4079545190056917),(-4305441243766195,-3891122327839094)]),((880,12494,3,0),[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9686649043899065,-9149062643003164),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,12509,0,0),[(73100456770960552,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(14034199304469142,14958332363542030),(-8879972565267777,-8610882487532389),(13598483966856391,14707638769708512),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2391397711190866)]),((880,12510,0,0),[(73100456770960552,75458536021636699),(351059048444411348,351943328163414903),(0,3537118876014220),(14958332363542030,16318180760227669),(-8879972565267777,-8610882487532389),(13598483966856391,14958332363542030),(-9687242798473938,-9552697759606245),(2719696793371278,4079545190056917),(-4305441243766195,-3474999810333226)]),((880,12510,1,0),[(70742377520284405,75458536021636699),(351059048444411348,351943328163414903),(0,3537118876014220),(14958332363542030,16318180760227669),(-9149062643003164,-8610882487532389),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-3301178879115234)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12474S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12474S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12474S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12474S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12474S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12474S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12484S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12484S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12484S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12492S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12492S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12492S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12492S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12492S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12492S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12492S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12492S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12492S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12492S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12492S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12492S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12493S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12493S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12493S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12493S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12493S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12493S1O0.localLedger at h
  simp at h
theorem linksP880L12493S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12493S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12493S4O0.localLedger at h
  simp at h
theorem linksP880L12493S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12493S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12493S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12494S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12494S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12494S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12494S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12494S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12494S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12509S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12509S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12509S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12510S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12510S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12510S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12510S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12510S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12510S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0021
