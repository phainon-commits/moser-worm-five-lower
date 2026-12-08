import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0286Block0000
import Cloud.Route.Crop.Target0286
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0286Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((286,66,2,0),[(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8468360492860712),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]),((286,331,0,0),[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(3229080932824645,4305441243766194),(0,10878787173485113),(0,6288082164713749)]),((286,331,1,0),[(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-21516855866023363,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,7426541710197184)]),((286,582,0,0),[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(-2719696793371279,0),(1614540466412322,2152720621883097),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(0,5439393586742556),(0,6873217930763399)]),((286,743,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3767261088295419,4305441243766194),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5377797314207056),(0,2770400479704037)]),((286,743,1,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(3229080932824645,3767261088295419),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(0,5377782182112308),(0,2708508771032980)]),((286,1050,0,0),[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(7534522176590839,8610882487532388),(0,10878787173485113),(0,6139820062101011)]),((286,1117,0,0),[(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-10878787173485114,-5439393586742557),(8072702332061613,8610882487532388),(0,5439393586742556),(0,7191775907093794)]),((286,1117,1,0),[(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,7996866037792338)]),((286,1223,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,4782688056566616),(0,3070236451951497)]),((286,1223,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5376521894792584),(0,3389236141333345)]),((286,1223,2,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,5380082981089939),(0,3329229459322320)]),((286,1598,0,0),[(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(-8159090380113836,-6799241983428197),(8072702332061613,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2414675916944819)]),((286,2373,1,0),[(0,18864634005409174),(113187804032455044,120262041784483484),(0,14148475504056880),(-21335895468388094,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0286.rows batchQueries = true := by native_decide
theorem linksP286L66S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L66S2O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L66S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP286L331S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L331S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L331S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP286L331S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L331S1O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L331S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP286L582S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L582S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L582S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP286L743S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L743S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L743S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP286L743S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L743S1O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L743S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP286L1050S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1050S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1050S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP286L1117S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1117S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1117S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP286L1117S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1117S1O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1117S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP286L1223S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1223S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1223S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP286L1223S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1223S1O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1223S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP286L1223S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1223S2O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1223S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP286L1223S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1223S4O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1223S4O0.localLedger at h
  simp at h
theorem linksP286L1598S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L1598S0O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L1598S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP286L2373S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L2373S1O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L2373S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP286L2376S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P286L2376S1O0.localLedger k = some b → Target0286.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P286L2376S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0286Block0000
