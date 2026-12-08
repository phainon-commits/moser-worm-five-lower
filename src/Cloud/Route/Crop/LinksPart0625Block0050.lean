import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0050
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0050
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8279,3,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4599669694045623),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8279,5,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4563230168740642),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8280,0,0),[(62489100142917890,63668139768255964),(321877817717294032,325414936593308252),(7074237752028440,7958517471031995),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-7129662261033099),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8280,1,0),[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6882128572842128),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8280,4,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-4599668973469682),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8280,6,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-4563229448164702),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8295,0,0),[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12215735126353544,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8295,1,0),[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(7074237752028440,7958517471031995),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-11952074948616885,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8295,3,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12149486815546954,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8295,6,0),[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-12806525251807350,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8307,5,0),[(63668139768255964,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(8839014578456653,9178976677628063),(-10763603109415486,-9689751123322397),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((625,8310,1,0),[(64847179393594037,66026219018932111),(313035020527258482,313919300246262037),(7074237752028440,8842797190035550),(17678029156913308,17763019681706160),(-6458161865649292,-5919981710178518),(9263967202420915,9348957727213768),(-10763603109415486,-10257720608744391),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]),((625,8313,0,0),[(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(7074237752028440,8842797190035550),(17678029156913308,17763019681706160),(-6458161865649292,-5446137456968566),(9178976677628063,9518938776799473),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-1614540466412324,-1076360310941549)]),((625,8313,1,0),[(63668139768255964,66026219018932111),(314803579965265592,316572139403272702),(7074237752028440,8842797190035550),(17678029156913308,17763019681706160),(-6458161865649292,-5532955328569223),(9178976677628063,9518938776799473),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]),((625,8313,3,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5505319800103797),(8839014578456653,9518938776799473),(-11301783264886261,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8313,4,0),[(63668139768255964,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5505319800103797),(8839014578456653,9518938776799473),(-11301783264886261,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8279S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8279S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8279S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8279S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8279S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8279S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8280S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8280S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8280S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8280S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8280S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8280S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8280S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8280S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8280S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8280S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8280S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8280S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8295S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8295S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8295S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8295S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8295S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8295S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8295S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8295S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8295S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8295S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8295S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8295S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8307S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8307S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8307S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8310S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8310S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8310S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8313S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8313S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8313S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8313S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8313S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8313S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0050
