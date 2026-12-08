import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0023
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12680,34,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2362029197588827)]),((880,12680,47,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10369570567937885,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1075872481029911)]),((880,12680,48,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10469960487375585,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1064665363429192)]),((880,12681,20,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-136817194951694)]),((880,12682,16,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3884915286688668,-2152720621883098)]),((880,12682,18,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3876803763327819,-2152720621883098)]),((880,12682,19,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4227103830407861,-2152720621883098)]),((880,12682,21,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4223324409600572,-2152720621883098)]),((880,12683,2,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4292197057982024,-2152720621883098)]),((880,12683,7,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4297852858538060,-2152720621883098)]),((880,12683,8,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-9687242798473938,-8676486603448279),(4079545190056917,5439393586742556),(-2152720621883098,-48611494089866)]),((880,12686,9,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-10513285115790890,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-90123874015117)]),((880,12686,10,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10503187685138355,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-348361717800422)]),((880,12686,11,0),[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-10379483531149682,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-153663539861821)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12680S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S34O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12680S45O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S45O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S45O0.localLedger at h
  simp at h
theorem linksP880L12680S46O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S46O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S46O0.localLedger at h
  simp at h
theorem linksP880L12680S47O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S47O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S47O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12680S48O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S48O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S48O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12681S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12681S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12681S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12682S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12682S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12682S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12682S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12682S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12682S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12682S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12682S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12682S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12682S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12682S21O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12682S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12683S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12683S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12683S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12683S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12683S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12683S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12683S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12683S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12683S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12686S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12686S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12686S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12686S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12686S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12686S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12686S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12686S11O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12686S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0023
