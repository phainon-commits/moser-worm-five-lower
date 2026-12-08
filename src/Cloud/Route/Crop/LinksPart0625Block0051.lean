import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0051
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0051
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8313,10,0),[(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6012019433891282,-5381801554707744),(8839014578456653,9518938776799473),(-10606408026869865,-9809438066443455),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]),((625,8313,11,0),[(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6292794010787889,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9736366622057413),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((625,8313,12,0),[(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(8842797190035550,10611356628042660),(17678029156913308,18017991256084717),(-6413685036305321,-5381801554707744),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]),((625,8313,17,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6081677510047747,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8313,18,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6284962791467847,-5381801554707744),(8839014578456653,9518938776799473),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8315,1,0),[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5614783932358694),(9518938776799473,10198862975142293),(-11839963420357035,-11301783264886261),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8316,5,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5407937564641239),(9518938776799473,10198862975142293),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8316,6,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5407937564641239),(9518938776799473,10198862975142293),(-11301783264886261,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8316,15,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6110658353793861,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8316,16,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6300156135170745,-5381801554707744),(9518938776799473,10198862975142293),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8317,1,0),[(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11570110612988756,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8317,2,0),[(63668139768255964,64847179393594037),(314803579965265592,316572139403272702),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11698482657919205,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8317,3,0),[(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9793222946057100),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8317,4,0),[(63668139768255964,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9793222946057100),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8327,0,0),[(62489100142917890,63668139768255964),(321877817717294032,325414936593308252),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6685236241165073),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8313S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S9O0.localLedger at h
  simp at h
theorem linksP625L8313S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8313S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8313S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8313S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S17O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8313S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8315S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8315S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8315S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8316S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8316S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8316S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8316S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8316S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8316S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8316S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8316S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8316S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8316S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8316S16O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8316S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8317S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8317S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8317S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8317S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8317S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8317S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8317S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8317S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8317S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8317S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8317S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8317S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8327S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8327S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8327S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0051
