import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0054
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0054
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8443,5,0),[(63668139768255964,64847179393594037),(318340698841279812,321877817717294032),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-9687242798473938,-8885486772651527),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,8446,0,0),[(64257659580925000,64847179393594037),(313035020527258482,314803579965265592),(7074237752028440,7958517471031995),(18357953355256127,18527934404841832),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11193647874665423,-10763603109415486),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8446,1,0),[(64257659580925000,64847179393594037),(311266461089251372,313035020527258482),(7074237752028440,7958517471031995),(18357953355256127,18527934404841832),(-6458161865649292,-5919981710178518),(9522823221550073,10878787173485113),(-10906264175243656,-10763603109415486),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8446,2,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11523559966088374,-10763603109415486),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8446,3,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(7074237752028440,7958517471031995),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-10763603109415486,-9813419248514050),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8448,0,0),[(64257659580925000,64847179393594037),(313035020527258482,314803579965265592),(7958517471031995,8842797190035550),(17678029156913308,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-11332477638218596,-10763603109415486),(4079545190056917,4249526239642621),(-1614540466412324,-1076360310941549)]),((625,8448,1,0),[(63668139768255964,64847179393594037),(311266461089251372,314803579965265592),(7958517471031995,8842797190035550),(17678029156913308,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11328528161489378,-10763603109415486),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8448,2,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(7958517471031995,8842797190035550),(17678029156913308,19037877553598947),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11593235336067408,-10763603109415486),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8448,7,0),[(63668139768255964,64847179393594037),(318340698841279812,321877817717294032),(7958517471031995,8842797190035550),(17678029156913308,19037877553598947),(-6434480137368727,-5919981710178518),(9518938776799473,10878787173485113),(-9687242798473938,-8799775705695293),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]),((625,8449,3,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-5919981710178518,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8673131601869873),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((625,8449,5,0),[(63668139768255964,64847179393594037),(314803579965265592,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-9687242798473938,-8647499995094642),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((625,8461,0,0),[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(7958517471031995,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-6189071787913905),(8159090380113834,9518938776799473),(-11548034327903356,-10763603109415486),(4079545190056917,4759469388399736),(-1749085505280018,-1614540466412324)]),((625,8461,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7958517471031995,8842797190035550),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11757966201797515,-10763603109415486),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((625,8488,0,0),[(65436699206263074,66026219018932111),(313035020527258482,314803579965265592),(7958517471031995,8400657330533772),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11312183337433754,-10763603109415486),(4759469388399736,5439393586742556),(-1883630544147711,-1614540466412324)]),((625,8516,0,0),[(64847179393594037,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12801608762166142,-8610882487532389),(4079545190056917,4759469388399736),(-1076360310941549,0)]),((625,8516,3,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12871257470835382,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8443S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8443S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8443S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8446S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8446S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8446S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8446S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8446S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8446S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8446S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8446S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8446S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8446S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8446S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8446S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8448S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8448S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8448S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8448S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8448S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8448S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8448S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8448S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8448S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8448S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8448S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8448S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8449S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8449S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8449S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8449S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8449S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8449S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8461S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8461S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8461S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8461S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8461S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8461S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8488S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8488S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8488S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8516S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8516S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8516S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8516S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8516S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8516S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0054
