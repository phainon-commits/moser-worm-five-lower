import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0052
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0052
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8327,4,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-5903597254446173,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-5507503865779086),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8360,2,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5239562025804694),(8159090380113834,10878787173485113),(-12766358907738728,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8367,1,0),[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(7074237752028440,7958517471031995),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6921956966794712),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8367,4,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-5343928803857348),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8367,5,0),[(61310060517579817,63668139768255964),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-5265654080605827),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8374,0,0),[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5392422123492992),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]),((625,8374,1,0),[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5392422123492992),(9518938776799473,10198862975142293),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-941815272073856)]),((625,8374,3,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6418794640298551,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8710333496519774),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8387,0,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5471753931649049),(8159090380113834,9518938776799473),(-11755155955630036,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]),((625,8387,1,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4416420747223708),(8159090380113834,10878787173485113),(-12062562298707121,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8399,1,0),[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7323912961312724),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8399,2,0),[(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-6549155474824446),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8399,3,0),[(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-6699515894575569),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8399,4,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6330730892896978,-5381801554707744),(6799241983428195,8159090380113834),(-6458161865649292,-5381231579138902),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8399,5,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6368964652293502,-5381801554707744),(8159090380113834,9518938776799473),(-6458161865649292,-5341065955646221),(2719696793371278,4079545190056917),(-1076360310941549,-538180155470775)]),((625,8401,0,0),[(63668139768255964,66026219018932111),(325414936593308252,328952055469322472),(8842797190035550,9284937049537327),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-8610882487532389,-7571291005100573),(3399620991714097,4079545190056917),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8327S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8327S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8327S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8360S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8360S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8360S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8367S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8367S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8367S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8367S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8367S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8367S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8367S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8367S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8367S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8374S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8374S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8374S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8374S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8374S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8374S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8374S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8374S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8374S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8387S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8387S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8387S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8387S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8387S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8387S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8399S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8399S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8399S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8399S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8399S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8399S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8399S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8399S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8399S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8399S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8399S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8399S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8399S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8399S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8399S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8401S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8401S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8401S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0052
