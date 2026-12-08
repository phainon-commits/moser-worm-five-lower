import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0141
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0141
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,27624,6,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-506911483113955)]),((768,27626,0,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9546234733852997,-9149062643003164),(-11558711371827934,-10878787173485114),(-9687242798473938,-9418152720738551),(-2719696793371279,-1359848396685640),(-2152720621883098,-1384848959081083)]),((768,27629,0,0),[(70742377520284405,71921417145622478),(346416579919642684,346637649849393573),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9418152720738551,-9149062643003164),(-12238635570170754,-11558711371827934),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2912872754635828,-2152720621883098)]),((768,27629,1,0),[(70742377520284405,71921417145622478),(346195509989891795,346416579919642684),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9418152720738551,-9149062643003164),(-12238635570170754,-11558711371827934),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2909006144139753,-2152720621883098)]),((768,27630,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-11558711371827934,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3228866921770353,-2152720621883098)]),((768,27631,1,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9528822736829672,-9149062643003164),(-13134893148990068,-12238635570170754),(-10225422953944712,-9768850185449711),(-2719696793371279,-1359848396685640),(-3442165326457964,-2152720621883098)]),((768,27631,3,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3508693220729422,-2152720621883098)]),((768,27631,4,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9491679929406882,-9149062643003164),(-13091059793960856,-12238635570170754),(-10225422953944712,-9826244779676861),(-2719696793371279,-1359848396685640),(-2152720621883098,-1197933001298579)]),((768,27631,5,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-523574801735226)]),((768,27631,6,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-489122624873812)]),((768,27634,0,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9399353254742025,-9149062643003164),(-11558711371827934,-10878787173485114),(-9687242798473938,-9552697759606245),(-2719696793371279,-1359848396685640),(-2152720621883098,-1303677520549238)]),((768,27634,1,0),[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-12220669630393261,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1239997342394159)]),((768,27638,0,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11218749272656524,-10878787173485114),(-9418152720738551,-9149062643003164),(-12238635570170754,-10878787173485114),(-10225422953944712,-10090877915077019),(-4079545190056918,-2719696793371279),(-2152720621883098,-1324556208421727)]),((768,27638,1,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-11218749272656524,-10878787173485114),(-9418152720738551,-9149062643003164),(-12203054430954750,-10878787173485114),(-10225422953944712,-10090877915077019),(-4079545190056918,-2719696793371279),(-2152720621883098,-1563458117422895)]),((768,27638,4,0),[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10950635079924390),(-9243719660259206,-9149062643003164),(-12584215324409356,-12238635570170754),(-10225422953944712,-10063877754447020),(-2719696793371279,-1359848396685640),(-2152720621883098,-1422566065528355)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L27624S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27624S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27624S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L27626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27626S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L27629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27629S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L27629S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27629S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27629S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L27630S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27630S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27630S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L27631S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27631S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27631S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L27631S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27631S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27631S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L27631S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27631S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27631S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L27631S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27631S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27631S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L27631S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27631S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27631S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L27634S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27634S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27634S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L27634S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27634S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27634S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L27638S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27638S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27638S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L27638S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27638S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27638S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L27638S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27638S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27638S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L27647S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L27647S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L27647S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0141
