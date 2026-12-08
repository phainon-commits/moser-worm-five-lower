import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0029
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,14570,1,0),[(4716158501352293,7074237752028440),(155633230544625685,162707468296654125),(17685594380071100,19454153818078210),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,15934315545268821),(0,1359848396685639),(4305441243766194,8610882487532388)]),((382,14663,6,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,17029957747798978),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,14664,5,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10617624511957809),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14664,6,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,16303738977230589),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14664,7,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,16960290304155288),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14772,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(9473670574928981,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,14772,5,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9002817432447545,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,14773,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8821550069461674,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14773,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(10319014959960873,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14773,7,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(9926904194516264,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14773,8,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(12916323731298582,15727747319864352),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14773,9,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(12916323731298582,16852925209614716),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14773,10,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8861503123051943,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14773,11,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,16337245758458225),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]),((382,14774,2,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,16318180760227669),(8827271442428285,12916323731298582),(0,2719696793371278),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L14570S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14570S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14570S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L14663S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14663S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14663S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L14664S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14664S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14664S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L14664S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14664S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14664S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L14664S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14664S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14664S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L14772S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14772S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14772S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L14772S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14772S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14772S3O0.localLedger at h
  simp at h
theorem linksP382L14772S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14772S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14772S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L14773S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L14773S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L14773S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L14773S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L14773S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L14773S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L14773S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14773S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14773S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L14774S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14774S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14774S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0029
