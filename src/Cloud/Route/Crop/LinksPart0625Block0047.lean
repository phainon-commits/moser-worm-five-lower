import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0047
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0047
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,7612,12,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-5396891856051165),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,13,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5359038560751161),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,14,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4349219114447996),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,15,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4311365819147992),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,18,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5264826138850332),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7643,2,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7786145853819404,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,7744,0,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,7958517471031995),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6999811594272991),(2039772595028458,2719696793371278),(-1076360310941549,-538180155470775)]),((625,7744,2,0),[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6633665341688068),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((625,7750,0,0),[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,7958517471031995),(16318180760227669,17633854429032343),(-8610882487532389,-7021364020649736),(5533085032238491,8159090380113834),(-13294516572454767,-12916323731298583),(2039772595028458,2719696793371278),(-4305441243766195,-3229080932824647)]),((625,7750,1,0),[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-13571699798864524,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]),((625,7768,2,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8140677863397294,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8858144518593836),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,7768,4,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8180056617963081,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8821032695936482),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,7824,1,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4372293397210822),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((625,7828,7,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-5170796022662418),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,7828,8,0),[(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6366881467249865),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,7828,9,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5134356497357438),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L7612S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L7612S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L7612S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S14O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L7612S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L7612S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L7643S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7643S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7643S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L7744S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7744S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7744S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L7744S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7744S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7744S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L7750S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7750S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7750S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L7750S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7750S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7750S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L7768S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7768S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7768S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L7768S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7768S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7768S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L7824S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7824S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7824S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L7828S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7828S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7828S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L7828S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7828S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7828S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L7828S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7828S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7828S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0047
