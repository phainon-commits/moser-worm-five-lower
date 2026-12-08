import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0254
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0254
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34626,41,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-318645166019180)]),((768,34626,42,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-382723102093348)]),((768,34626,43,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8625598089386813),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,34626,44,0),[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8766686137937136),(-1359848396685640,0),(-2152720621883098,-3285105712189)]),((768,34627,4,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10496716192617808,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,34627,9,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4099623858491601,-2152720621883098)]),((768,34627,13,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10496716192617808,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,34627,24,0),[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10694947354392089,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34629,0,0),[(70742377520284405,73100456770960552),(344426950551884685,344869090411386463),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-12068654520585049,-11898673470999344),(-9687242798473938,-8617592490689200),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34629,1,0),[(70742377520284405,73100456770960552),(343984810692382908,344426950551884685),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-12068654520585049,-11898673470999344),(-9687242798473938,-8764598629437857),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34629,2,0),[(70742377520284405,73100456770960552),(344426950551884685,344869090411386463),(1768559438007110,3537118876014220),(-10538825074313705,-10198862975142295),(-8072702332061615,-7534522176590841),(-12238635570170754,-12068654520585049),(-9687242798473938,-8721190414213469),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34629,6,0),[(70742377520284405,73100456770960552),(343984810692382908,344426950551884685),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-8072702332061615,-7534522176590841),(-12238635570170754,-12068654520585049),(-9687242798473938,-8705972570928599),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34629,7,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10262837418497024),(-7734286723966248,-7534522176590841),(-12238635570170754,-11898673470999344),(-9486997626946297,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-734302191467564)]),((768,34629,10,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-12238635570170754,-11898673470999344),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-54113091394662)]),((768,34629,15,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-10878787173485114,-10262837418497024),(-7734286723966248,-7534522176590841),(-12238635570170754,-11898673470999344),(-9486997626946297,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-727306840238362)]),((768,34629,18,0),[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-12238635570170754,-11898673470999344),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-133038494720345)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34626S41O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S41O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S41O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34626S42O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S42O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S42O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34626S43O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S43O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S43O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34626S44O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34626S44O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34626S44O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34627S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34627S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34627S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34627S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34627S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34627S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34627S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34627S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34627S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34627S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34627S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34627S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34629S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34629S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34629S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34629S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34629S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34629S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34629S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34629S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34629S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0254
