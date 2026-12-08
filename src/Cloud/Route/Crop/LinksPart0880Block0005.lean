import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0005
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,9574,17,0),[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8596093386932045,-7534522176590841),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((880,9578,20,0),[(68384298269608258,69563337894946331),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8445551382043946,-7534522176590841),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((880,9578,22,0),[(68384298269608258,69563337894946331),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8560929281041536,-7534522176590841),(4079545190056917,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((880,10085,1,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-4036351166030808),(2719696793371278,5439393586742556),(-6458161865649292,-4845768715539298),(0,2719696793371278),(-2152720621883098,0)]),((880,10142,9,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-11986963073922229,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,10142,13,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(3650125704579245,5439393586742556),(-11484161035396256,-10763603109415486),(8159090380113834,10308140027868670),(-12823953822077304,-10763603109415486),(0,2719696793371278),(-4294850939170440,-2152720621883098)]),((880,10142,25,0),[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-12579411965190788,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((880,10282,0,0),[(69563337894946331,70742377520284405),(346637649849393573,348406209287400683),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2228879013597723)]),((880,10287,0,0),[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(5305678314021330,7074237752028440),(10878787173485113,11218749272656522),(-10541477649458229,-9687242798473938),(4419507289228326,4759469388399736),(-12604763267925211,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2651173264032940)]),((880,10287,1,0),[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(10878787173485113,11218749272656522),(-10651398626859326,-9687242798473938),(4419507289228326,4759469388399736),(-12747904237329674,-11839963420357035),(1359848396685639,2719696793371278),(-3229080932824647,-2542257490068672)]),((880,10287,3,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-3229080932824647,-2231451469704877)]),((880,10287,4,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-10602480167418858,-9687242798473938),(4079545190056917,4759469388399736),(-12804122851622125,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]),((880,10291,0,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2880276781396830)]),((880,10291,1,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-12765510789856902,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((880,10291,2,0),[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,3537118876014220),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-12728497686103380,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2807719107656279)]),((880,10293,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(11558711371827932,11728692421413637),(-10225422953944712,-9687242798473938),(4589488338814031,4759469388399736),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-4305441243766195,-3472397090036576)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L9574S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9574S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9574S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L9578S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9578S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9578S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L9578S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L9578S22O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L9578S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L10085S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10085S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10085S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L10142S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10142S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10142S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L10142S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10142S13O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10142S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L10142S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10142S25O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10142S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L10282S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10282S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10282S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L10287S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10287S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10287S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L10287S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10287S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10287S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L10287S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10287S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10287S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L10287S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10287S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10287S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L10291S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10291S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10291S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L10291S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10291S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10291S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L10291S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10291S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10291S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L10293S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L10293S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L10293S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0005
