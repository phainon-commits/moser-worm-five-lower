import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0063
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0063
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,9865,5,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7480599317244438,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((625,9865,11,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7480599317244438,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((625,9875,3,0),[(63668139768255964,66026219018932111),(321877817717294032,325414936593308252),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8625951892173540),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]),((625,9897,0,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-5563022080257489),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((625,9897,1,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15283331388059491,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9897,4,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5111146025741881),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9904,1,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7051424287154539,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6870654842143469),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9904,2,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8180959499616376,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-5633830195614799),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9904,3,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8814072652928358),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9904,7,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7314809925457913,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-6799600289814549),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,9904,8,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8431734338387173,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5563231767856139),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,10678,0,0),[(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5779355685913965),(-1076360310941549,-807270233206162)]),((625,10754,2,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4977741478443823),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,10756,6,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-5197385995438354),(5439393586742556,8159090380113834),(-2152720621883098,0)]),((625,10847,1,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6364387553920213,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5662549470294556),(6799241983428195,8159090380113834),(-1076360310941549,0)]),((625,10847,2,0),[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4439138344896046),(6799241983428195,8159090380113834),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L9865S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9865S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9865S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L9865S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9865S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9865S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L9875S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9875S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9875S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L9897S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9897S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9897S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L9897S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9897S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9897S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L9897S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9897S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9897S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L9904S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9904S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9904S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L9904S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9904S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9904S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L9904S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9904S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9904S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L9904S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9904S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9904S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L9904S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L9904S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L9904S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L10678S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10678S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10678S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L10754S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10754S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10754S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L10756S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10756S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10756S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L10847S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10847S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10847S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L10847S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L10847S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L10847S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0063
