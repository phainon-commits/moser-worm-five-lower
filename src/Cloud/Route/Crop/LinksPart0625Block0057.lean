import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0057
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0057
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8769,4,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-5092999761835310),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8775,0,0),[(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6709093069399150),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3334227374044791,-2152720621883098)]),((625,8785,0,0),[(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(1359848396685639,2719696793371278),(-3334241064987658,-2152720621883098)]),((625,8797,0,0),[(66026219018932111,70742377520284405),(318340698841279812,320109258279286922),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4253379632073792,-2152720621883098)]),((625,8992,9,0),[(68384298269608258,70742377520284405),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7372751436823811,-6458161865649292),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((625,9386,0,0),[(70152857707615368,70742377520284405),(314803579965265592,318340698841279812),(10611356628042660,11053496487544437),(17678029156913308,19037877553598947),(-8350480033622184,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(3739583090885507,4079545190056917),(-1076360310941549,0)]),((625,9528,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1875360854367947),(2719696793371278,5439393586742556),(-2188090091916615,0)]),((625,9528,1,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-2342769643854370),(2719696793371278,5439393586742556),(-2270219175873224,0)]),((625,9528,2,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2783878132092890),(2719696793371278,5439393586742556),(-1902854429373119,0)]),((625,9528,3,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1460858191576051),(0,2719696793371278),(-3781507595212659,0)]),((625,9528,4,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-4305441243766195,-1993182226379363),(0,2719696793371278),(-3900393257888015,0)]),((625,9528,5,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-4305441243766195,-2495871134482696),(0,2719696793371278),(-3571921597769882,0)]),((625,9562,0,0),[(61310060517579817,62489100142917890),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873),(0,2719696793371278),(-6275046945952288,-4305441243766195),(0,2719696793371278),(-3892214000388770,0)]),((625,9562,3,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(0,2719696793371278),(-4305441243766195,-1774721615654875),(0,5439393586742556),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8769S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8769S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8769S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8775S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8775S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8775S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8785S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8785S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8785S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8785S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8785S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8785S1O0.localLedger at h
  simp at h
theorem linksP625L8797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8797S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8992S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8992S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8992S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L9384S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9384S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9384S0O0.localLedger at h
  simp at h
theorem linksP625L9386S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9386S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9386S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L9528S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9528S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9528S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L9528S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9528S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9528S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L9528S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9528S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9528S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L9528S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9528S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9528S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L9528S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9528S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9528S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L9528S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9528S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9528S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L9562S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9562S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9562S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L9562S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9562S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9562S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0057
