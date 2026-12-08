import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0049
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0049
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,8095,0,0),[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(8842797190035550,9727076909039105),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6841014671411908),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]),((625,8095,1,0),[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(8842797190035550,10611356628042660),(13598483966856391,16318180760227669),(-8592775855302538,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6778841217548162),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,8101,0,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(8842797190035550,9284937049537327),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-10851333950732603),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8101,1,0),[(63668139768255964,66026219018932111),(321877817717294032,325414936593308252),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(-8328134253135083,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-9572426948709842),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((625,8129,2,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7714029893130305,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9034975295514792),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,8129,4,0),[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8557408546996843,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,8147,0,0),[(62489100142917890,63668139768255964),(328952055469322472,332489174345336692),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7291273032941365,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7489592104980370),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,8147,1,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8219692618139584,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,8147,2,0),[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8609892416190308,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,8213,0,0),[(64847179393594037,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12802827256081323,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((625,8213,1,0),[(64847179393594037,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12536905190467814,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((625,8213,2,0),[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7076322347622464,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9672121512365077),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8213,3,0),[(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7911134794709773,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8759299513972308),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8220,0,0),[(64847179393594037,66026219018932111),(328952055469322472,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6793703816894426,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7909158975481252),(4079545190056917,5439393586742556),(-1076360310941549,-538180155470775)]),((625,8220,1,0),[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8009189327524704,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6486518690631037),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,8279,1,0),[(62489100142917890,63668139768255964),(325414936593308252,328952055469322472),(7074237752028440,7958517471031995),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6605097387955791),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L8095S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8095S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8095S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L8095S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8095S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8095S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L8101S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8101S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8101S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L8101S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8101S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8101S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L8129S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8129S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8129S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L8129S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8129S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8129S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L8147S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8147S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8147S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L8147S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8147S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8147S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L8147S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8147S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8147S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L8213S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8213S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8213S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L8213S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8213S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8213S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L8213S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8213S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8213S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L8213S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8213S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8213S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L8220S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8220S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8220S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L8220S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8220S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8220S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L8279S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L8279S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L8279S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0049
