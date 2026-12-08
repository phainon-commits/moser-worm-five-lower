import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0048
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0048
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,7828,10,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5393920921448981),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,7829,1,0),[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8728812666510801),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,8,0),[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8175915468033721,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7453262827794268),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,9,0),[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7986196469843142,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-7794521828550372),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,10,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6403328198314249),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,11,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5170803228421822),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,12,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6366888673009269),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,13,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6484892350733601),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,14,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5134363703116842),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7829,15,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5097923457235921),(2719696793371278,4079545190056917),(-2152720621883098,0)]),((625,7853,2,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8394022275971483,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((625,7863,0,0),[(61310060517579817,63668139768255964),(328952055469322472,332489174345336692),(7074237752028440,7958517471031995),(13598483966856391,14958332363542030),(-8007159465100656,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6972875745045673),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((625,7984,0,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-13699098345699521,-12916323731298583),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647)]),((625,7984,1,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13834967262713676,-12916323731298583),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647)]),((625,7984,2,0),[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-14123907406166662,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((625,7984,6,0),[(63668139768255964,66026219018932111),(321877817717294032,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-7973361571193106,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L7828S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7828S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7828S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L7829S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L7829S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L7829S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L7829S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L7829S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L7829S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L7829S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L7829S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L7829S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7829S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7829S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L7853S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7853S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7853S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L7863S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7863S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7863S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L7984S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7984S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7984S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L7984S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7984S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7984S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L7984S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7984S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7984S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L7984S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7984S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7984S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0048
