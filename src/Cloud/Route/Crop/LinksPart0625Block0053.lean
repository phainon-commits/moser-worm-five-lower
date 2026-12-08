import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0053
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0053
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8401,1,0),[(63668139768255964,66026219018932111),(328952055469322472,332489174345336692),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6894831606095074),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8402,0,0),[(64847179393594037,66026219018932111),(321877817717294032,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6079348608608441,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-7839263829840402),(2719696793371278,4079545190056917),(-1076360310941549,-807270233206162)]),((625,8402,1,0),[(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6507792974694794),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8402,2,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-5924857126991124,-5381801554707744),(5439393586742556,8159090380113834),(-6458161865649292,-5393683851964597),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8402,4,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6271803633644641,-5381801554707744),(8159090380113834,10878787173485113),(-6458161865649292,-5304422507350113),(2719696793371278,4079545190056917),(-1076360310941549,0)]),((625,8429,2,0),[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-10763603109415486,-9939061751782343),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8435,0,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11773608464311268,-10763603109415486),(4759469388399736,5099431487571146),(-2152720621883098,-1076360310941549)]),((625,8435,1,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-11967678300029858,-10763603109415486),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8435,2,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-12208844979211637,-10763603109415486),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8435,3,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-12292359730701596,-10763603109415486),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8435,4,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-10763603109415486,-8851778950736525),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8435,5,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-10763603109415486,-8885533610087652),(4759469388399736,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8443,0,0),[(64257659580925000,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,7958517471031995),(18357953355256127,18527934404841832),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11240885230436986,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,8443,1,0),[(64257659580925000,64847179393594037),(311266461089251372,313035020527258482),(7074237752028440,7958517471031995),(18357953355256127,18527934404841832),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11044962793975681,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,8443,2,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11642390864992261,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,8443,3,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-9735267023172394),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8401S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8401S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8401S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8402S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8402S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8402S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8402S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8402S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8402S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8402S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8402S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8402S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8402S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8402S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8402S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8429S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8429S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8429S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8435S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8435S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8435S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8435S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8435S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8435S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8435S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8435S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8435S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8435S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8435S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8435S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8435S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8435S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8435S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8435S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8435S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8435S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8443S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8443S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8443S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8443S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8443S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8443S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8443S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8443S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8443S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8443S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8443S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8443S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0053
