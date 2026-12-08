import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0030
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,14794,2,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,9515405612819810),(16318180760227669,19037877553598947),(9572696444111544,10763603109415485),(1359848396685639,2719696793371278),(5292175598667427,6458161865649291)]),((382,14804,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(17685594380071100,19454153818078210),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12464253121279073),(0,2719696793371278),(4305441243766194,5381801554707742)]),((382,15118,1,0),[(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(14148475504056880,17685594380071100),(19037877553598947,20397725950284586),(9141596755684892,10763603109415485),(10878787173485113,13598483966856391),(10763603109415485,12621937474888211),(2719696793371278,4079545190056917),(5381801554707742,5919981710178516)]),((382,15187,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12714390970918575),(16318180760227669,21757574346970226),(9947950056006921,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15187,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15187,3,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(10878787173485113,16318180760227669),(8857966536336562,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15187,4,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(10878787173485113,16318180760227669),(12916323731298582,16663166579747416),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15187,5,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(16318180760227669,21757574346970226),(9440462112140662,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15187,6,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12633522174281689),(16318180760227669,21506537218557132),(12916323731298582,16050081114122335),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15187,7,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(16318180760227669,21757574346970226),(12916323731298582,17178798472891842),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]),((382,15257,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8614648217396810,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,15257,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9584282584656903,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,15257,6,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(9900105975293558,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,15257,7,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,16174034587386378),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,15257,8,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8651881096812148,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,15257,9,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9458152972052914,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L14794S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14794S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14794S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L14804S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14804S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14804S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L15118S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15118S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15118S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L15187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L15187S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L15187S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L15187S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L15187S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L15187S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L15187S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15187S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15187S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L15257S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15257S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15257S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L15257S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15257S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15257S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L15257S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15257S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15257S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L15257S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15257S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15257S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L15257S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15257S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15257S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L15257S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L15257S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L15257S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0030
