import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0056
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0056
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8594,3,0),[(63668139768255964,66026219018932111),(318340698841279812,321877817717294032),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-7678591247806512,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8594,4,0),[(63668139768255964,66026219018932111),(321877817717294032,325414936593308252),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8147849035155948,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8629,0,0),[(64847179393594037,66026219018932111),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(17338067057741898,17678029156913308),(-6458161865649292,-6189071787913905),(10878787173485113,11218749272656522),(-11632789911162647,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8635,0,0),[(65731459112597592,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-6076553494535709),(10878787173485113,11048768223070817),(-11651359153146222,-11301783264886261),(2719696793371278,3399620991714097),(-1741322920818296,-1076360310941549)]),((625,8635,1,0),[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-11775355140390748,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8635,4,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-11755583257162680,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8635,5,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-11755583257162680,-10763603109415486),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8635,6,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-10763603109415486,-9926337101251185),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((625,8635,7,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-10763603109415486,-9926337101251185),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8689,4,0),[(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(10878787173485113,11558711371827932),(-12586077292639296,-11839963420357035),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,8736,0,0),[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(10878787173485113,11218749272656522),(-11735096562601757,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((625,8736,1,0),[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(8842797190035550,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5381801554707744),(10878787173485113,11558711371827932),(-11717143413047207,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8736,4,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5483974899597882),(10878787173485113,11558711371827932),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8756,0,0),[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12042956147945341,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]),((625,8756,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4486159527885496),(10878787173485113,13598483966856391),(-11773659625203035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]),((625,8769,1,0),[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12698990101344848,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8594S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8594S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8594S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8594S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8594S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8594S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8629S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8629S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8629S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8635S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8635S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8635S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8635S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8635S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8635S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8635S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8635S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8635S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8635S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8635S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8635S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8635S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8635S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8635S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8635S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8635S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8689S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8689S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8689S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8736S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8736S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8736S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8736S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8736S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8736S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8736S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8736S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8736S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8756S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8756S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8756S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8756S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8756S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8756S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8769S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8769S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8769S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0056
