import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0055
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0055
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8516,8,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6205374458277016,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6029802527523901),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8516,9,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5125536647847196),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8516,10,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6152626858289371),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8516,12,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4725215640137904),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8519,1,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4624587930639878),(8159090380113834,10878787173485113),(-12374165276060975,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8519,2,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4571076520155432),(8159090380113834,10878787173485113),(-12618077349575599,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8520,0,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5093358608653619),(9518938776799473,10878787173485113),(-11689196595775537,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]),((625,8520,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5638538438809237),(8159090380113834,9518938776799473),(-11656465154259749,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]),((625,8520,2,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4555094145797820),(8159090380113834,10878787173485113),(-11991682846331713,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8525,0,0),[(65436699206263074,66026219018932111),(328952055469322472,330720614907329582),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-8610882487532389,-7564173876537447),(4079545190056917,4759469388399736),(-1076360310941549,-941815272073856)]),((625,8525,1,0),[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-6458161865649292,-5658065326217575),(4079545190056917,4759469388399736),(-1076360310941549,-538180155470775)]),((625,8525,2,0),[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-5619716274670590),(4079545190056917,4759469388399736),(-1076360310941549,-538180155470775)]),((625,8530,0,0),[(64847179393594037,66026219018932111),(328952055469322472,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6846215788549565),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]),((625,8530,1,0),[(64847179393594037,66026219018932111),(325414936593308252,328952055469322472),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6451370437411217,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-7397223636910971),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]),((625,8530,3,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6174587130648371,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-5445718081771265),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8594,1,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-7258586987709820,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8999993495337199),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8516S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8516S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8516S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8516S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8516S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8516S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8516S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8516S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8516S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8516S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8516S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8516S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8519S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8519S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8519S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8519S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8519S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8519S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8520S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8520S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8520S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8520S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8520S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8520S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8520S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8520S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8520S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8525S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8525S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8525S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8525S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8525S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8525S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8525S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8525S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8525S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8530S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8530S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8530S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8530S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8530S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8530S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8530S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8530S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8530S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8594S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8594S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8594S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0055
