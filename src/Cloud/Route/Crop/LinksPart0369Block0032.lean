import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0032
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0032
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,5464,7,0),[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-7566864507098824,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((369,5464,8,0),[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8003246737744396,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-7591776979085556),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((369,5464,9,0),[(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-7841917711028820,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((369,5464,12,0),[(62489100142917890,63668139768255964),(215764251436867428,219301370312881648),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-6458161865649292,-4449103910151491),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((369,5469,0,0),[(63078619955586927,63668139768255964),(212227132560853208,215764251436867428),(7958517471031995,8400657330533772),(16318180760227669,17678029156913308),(-8220390856225811,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,5469,1,0),[(63078619955586927,63668139768255964),(212227132560853208,215764251436867428),(7958517471031995,8400657330533772),(16318180760227669,17678029156913308),(-8220390856225811,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((369,5610,0,0),[(66026219018932111,75458536021636699),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-16285885987731752,-12916323731298583),(3399620991714097,4079545190056917),(-4305441243766195,-2152720621883098)]),((369,5699,6,0),[(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12587730293846526,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,5699,7,0),[(68384298269608258,70742377520284405),(212227132560853208,215764251436867428),(7074237752028440,10611356628042660),(20397725950284586,21757574346970226),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-12533656834128584,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L5464S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L5464S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L5464S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L5464S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5464S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5464S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L5469S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5469S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5469S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L5469S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5469S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5469S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L5610S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5610S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5610S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L5699S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5699S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5699S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L5699S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5699S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5699S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L6102S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L6102S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L6102S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0032
