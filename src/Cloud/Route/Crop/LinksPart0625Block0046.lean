import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0046
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0046
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,7609,18,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-5916424226760865,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4821318132730348),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,19,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6068260386037885,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4585814459864010),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,21,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6068260386037885,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4319658207069877),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,22,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-7030375543360120,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,23,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-7203079581870524,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,24,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8489592983519927,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,25,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8489592983519927,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7609,26,0),[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8489592983519927,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,7612,1,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12621660053151165,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,4,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12449598768379580,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,5,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12277537483607994,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,9,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-5887557954589271,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6363614375936185),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,10,0),[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-5902597815616867,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,7612,11,0),[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-5434745151351169),(0,1359848396685639),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L7609S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S17O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S17O0.localLedger at h
  simp at h
theorem linksP625L7609S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L7609S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S19O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L7609S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S20O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S20O0.localLedger at h
  simp at h
theorem linksP625L7609S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S21O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L7609S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S22O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L7609S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S23O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L7609S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S24O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L7609S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S25O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L7609S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7609S26O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7609S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L7612S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L7612S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L7612S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L7612S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L7612S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L7612S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L7612S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L7612S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0046
