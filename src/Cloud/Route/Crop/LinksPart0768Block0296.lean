import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0296
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0296
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,36542,0,0),[(66026219018932111,70742377520284405),(348406209287400683,350174768725407793),(0,3537118876014220),(-1359848396685640,0),(-8879972565267777,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8668483887054427),(-1359848396685640,0),(-2152720621883098,-1883630544147711)]),((768,36609,6,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1141942089003287)]),((768,36609,8,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-8839014578456656,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1120489102106315)]),((768,36612,3,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10140100277420342,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-24909589682971)]),((768,36612,5,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10140098836268461,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-2806643287777)]),((768,36642,1,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-214787114580434)]),((768,36642,2,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-174010442690311)]),((768,36659,9,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-6119317785085377,-5779355685913967),(-8176838525813347,-7534522176590841),(-2039772595028460,-1699810495857050),(-9496650462243618,-8708882977151791),(-2719696793371279,-1359848396685640),(-1076360310941549,-558590468982017)]),((768,36659,11,0),[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-6119317785085377,-5779355685913967),(-8267641902940242,-7534522176590841),(-2039772595028460,-1699810495857050),(-9497896338044534,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-482624471043472)]),((768,36662,5,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-5779355685913967,-5439393586742557),(-8610882487532389,-7534522176590841),(-2039772595028460,-1699810495857050),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1197871752343646)]),((768,36662,7,0),[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-5779355685913967,-5439393586742557),(-8610882487532389,-7534522176590841),(-2039772595028460,-1699810495857050),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1177584657318208)]),((768,36671,1,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-64271050426189)]),((768,36735,3,0),[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-815648009376981)]),((768,36735,4,0),[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-604695079375304)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L36542S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36542S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36542S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L36609S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36609S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36609S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L36609S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36609S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36609S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L36612S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36612S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36612S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L36612S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36612S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36612S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L36642S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36642S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36642S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L36642S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36642S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36642S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L36659S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36659S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36659S5O0.localLedger at h
  simp at h
theorem linksP768L36659S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36659S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36659S6O0.localLedger at h
  simp at h
theorem linksP768L36659S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36659S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36659S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L36659S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36659S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36659S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L36662S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36662S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36662S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L36662S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36662S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36662S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L36671S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36671S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36671S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L36735S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36735S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36735S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L36735S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L36735S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L36735S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0296
