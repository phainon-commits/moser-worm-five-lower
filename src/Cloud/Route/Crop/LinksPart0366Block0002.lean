import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0002
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,2324,2,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8700928539345944,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2324,3,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(10763603109415485,12627869976605354),(2719696793371278,5439393586742556),(8855342198761701,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2324,4,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8649832499413649,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2324,5,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8700928539345944,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2324,6,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8649832499413649,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2324,7,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8700928539345944,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2324,8,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(8649832499413649,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2324,9,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,12411535064904985),(5439393586742556,8159090380113834),(9101562997589300,10763603109415485),(-2719696793371279,-1359848396685640),(1076360310941548,2152720621883097)]),((366,2324,10,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(10763603109415485,12449563460158501),(5439393586742556,8159090380113834),(9025374341685178,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]),((366,2471,0,0),[(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,15917034942063990),(0,2719696793371278),(9687242798473936,10225422953944710),(0,2719696793371278),(8610882487532388,11876050584027169),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]),((366,2471,1,0),[(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,5439393586742556),(8610882487532388,11998694050231603),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]),((366,2664,0,0),[(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12179181029474044),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,5919981710178516)]),((366,2664,4,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17161589678283704),(-5439393586742557,0),(5381801554707742,6458161865649291)]),((366,2664,6,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12379434127337028),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(5381801554707742,6458161865649291)]),((366,2758,0,0),[(7074237752028440,8253277377366513),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(10763603109415485,12540461953309526),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,4843621399236968)]),((366,2758,2,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,12623478786824682),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L2324S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L2324S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L2324S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L2324S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L2324S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L2324S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L2324S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L2324S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L2324S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2324S10O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2324S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L2471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2471S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L2471S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2471S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2471S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L2664S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2664S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2664S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L2664S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2664S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2664S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L2664S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2664S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2664S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L2758S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2758S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2758S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L2758S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2758S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2758S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0002
