import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0000
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,26,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(8610882487532388,12001489164304335),(0,5439393586742556),(8610882487532388,12916323731298582),(-7139204082599607,-6799241983428197),(0,2152720621883097)]),((366,26,1,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(8610882487532388,12023233984457160),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((366,27,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(1359848396685639,2039772595028458),(8610882487532388,11231611418084305),(0,5439393586742556),(8610882487532388,12916323731298582),(-7139204082599607,-6799241983428197),(0,2152720621883097)]),((366,27,1,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(8610882487532388,11265121802191643),(0,5439393586742556),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((366,56,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(0,339962099171409),(8610882487532388,11529884461117083),(0,2719696793371278),(8610882487532388,12916323731298582),(-7139204082599607,-6799241983428197),(4305441243766194,4843621399236968)]),((366,191,0,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(4430031706161533,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((366,483,0,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5630513384561233,8610882487532388),(-5779355685913967,-5439393586742557),(0,2152720621883097)]),((366,483,1,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(4544637868326976,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((366,544,1,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12850223138559771),(0,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((366,544,2,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12850223138559771),(0,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((366,637,0,0),[(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,18569874099074655),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(412764633623701,4305441243766194)]),((366,637,1,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(845486338492146,4305441243766194)]),((366,637,2,0),[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(139115832201504,4305441243766194)]),((366,637,3,0),[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(913678042609939,4305441243766194)]),((366,637,5,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8744440517505747,12916323731298582),(-6799241983428197,-5439393586742557),(950841746735001,4305441243766194)]),((366,659,0,0),[(7074237752028440,8253277377366513),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(182880732516380,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L26S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L26S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L26S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L26S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L26S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L26S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L27S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L27S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L27S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L27S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L27S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L27S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L56S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L56S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L56S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L191S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L191S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L191S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L483S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L483S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L483S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L483S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L483S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L483S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L544S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L544S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L544S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L544S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L544S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L544S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L637S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L637S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L637S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L637S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L637S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L637S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L637S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L637S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L637S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L637S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L637S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L637S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L637S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L637S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L637S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L659S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L659S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L659S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0000
