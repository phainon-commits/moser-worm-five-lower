import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0260
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0260
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34766,4,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-7977027861577756,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-551995037399725)]),((768,34766,7,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-202734040825710)]),((768,34766,9,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3225552272444609,-2152720621883098)]),((768,34766,11,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-7977027861577756,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-541279352590345)]),((768,34766,14,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-202453016208962)]),((768,34766,16,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-201298653552474)]),((768,34767,3,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,-56432625346743)]),((768,34769,0,0),[(70742377520284405,73100456770960552),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-7803612254326228,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8879972565267777),(-2039772595028460,-1359848396685640),(-2152720621883098,-1421005298041494)]),((768,34779,2,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-72378250331396)]),((768,34779,3,0),[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-29666832041355)]),((768,34781,0,0),[(68973818082277294,69563337894946331),(341331971535372243,343100530973379353),(0,3537118876014220),(-9518938776799475,-9178976677628066),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-92152295287284)]),((768,34783,1,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-76989936349824)]),((768,34783,4,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-35419910349343)]),((768,34783,7,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-56569534775415)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34765S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34765S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34765S0O0.localLedger at h
  simp at h
theorem linksP768L34766S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34766S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34766S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34766S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34766S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34766S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34766S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34766S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34766S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34766S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34766S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34766S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34766S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34766S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34766S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34766S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34766S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34766S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34767S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34767S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34767S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34769S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34769S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34769S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34779S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34779S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34779S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34779S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34779S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34779S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34781S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34781S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34781S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34781S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34781S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34781S1O0.localLedger at h
  simp at h
theorem linksP768L34783S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34783S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34783S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34783S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34783S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34783S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34783S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34783S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34783S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0260
