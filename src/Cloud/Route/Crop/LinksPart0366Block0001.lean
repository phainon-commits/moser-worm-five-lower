import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0001
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,659,2,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8632497604015945,12916323731298582),(-6799241983428197,-5439393586742557),(809360263721231,4305441243766194)]),((366,716,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(8610882487532388,11915391868644057),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((366,716,2,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(8610882487532388,11915391868644057),(0,2719696793371278),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((366,716,3,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(6799241983428195,8159090380113834),(8610882487532388,11915391868644057),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((366,778,0,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,8839014578456653),(4369604928377267,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5779355685913967,-5439393586742557),(0,2152720621883097)]),((366,778,1,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,8839014578456653),(4557017362982692,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5779355685913967,-5439393586742557),(0,2152720621883097)]),((366,778,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(4466907179910442,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((366,942,20,0),[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6431922813356321),(0,2719696793371278),(5381801554707742,6458161865649291),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((366,1829,26,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(185778888948585,2152720621883097)]),((366,2317,2,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,11854019695226013),(0,2719696793371278),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2317,5,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12303121532371160),(2719696793371278,5439393586742556),(8789685480802162,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2317,6,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(10763603109415485,12393816102531058),(2719696793371278,5439393586742556),(8647426496348723,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2322,7,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(10763603109415485,12562113819166043),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2322,8,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(10763603109415485,12597713152924540),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2324,0,0),[(4716158501352293,9432317002704587),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(9301435631355765,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2324,1,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(10763603109415485,12572781225387417),(2719696793371278,5439393586742556),(8946617553129544,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L659S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L659S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L659S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L716S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L716S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L716S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L716S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L716S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L716S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L716S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L716S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L716S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L778S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L778S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L778S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L778S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L778S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L778S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L778S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L778S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L778S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L942S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L942S20O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L942S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L1829S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L1829S26O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L1829S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L2317S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2317S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2317S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L2317S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2317S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2317S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L2317S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2317S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2317S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L2322S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2322S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2322S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L2322S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2322S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2322S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L2324S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L2324S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0001
