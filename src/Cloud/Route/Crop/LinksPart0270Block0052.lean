import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0052
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0052
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,13590,0,0),[(4716158501352293,5895198126690366),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(6727251943384678,6996342021120065),(-4079545190056918,-2719696793371279),(8610882487532388,8879972565267775),(-4079545190056918,-2719696793371279),(634294177278264,2152720621883097)]),((270,13591,1,0),[(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]),((270,13591,2,0),[(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-3001902073797508),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1049714853818203,2152720621883097)]),((270,13591,3,0),[(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-3203581191446503),(8610882487532388,9149062643003162),(-1359848396685640,0),(1141057942324442,2152720621883097)]),((270,13598,19,0),[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(56202041045822,2152720621883097)]),((270,13630,0,0),[(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(5381801554707742,6458161865649291),(-12238635570170754,-10878787173485114),(4432501840485153,6458161865649291),(-5439393586742557,-2719696793371279),(16782934227373,2152720621883097)]),((270,13640,0,0),[(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(4305441243766194,6023271227200305),(-16318180760227671,-13598483966856393),(4542260688299665,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,13640,1,0),[(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(0,3537118876014220),(-11558711371827934,-10878787173485114),(4305441243766194,6023271947776245),(-16318180760227671,-13598483966856393),(4542259247147784,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,13640,2,0),[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(4305441243766194,6409620988001582),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,13640,3,0),[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-12238635570170754,-10878787173485114),(4305441243766194,6409620988001582),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,13843,2,0),[(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4403544055169131,6458161865649291),(-2719696793371279,0),(353049784868529,4305441243766194)]),((270,13843,5,0),[(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(170695793364566,4305441243766194)]),((270,13843,7,0),[(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4403525320194681,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((270,13843,9,0),[(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4403544055169131,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]),((270,13844,1,0),[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-2719696793371279,0),(179584097589145,4305441243766194)]),((270,13847,4,0),[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(5101696392859747,6458161865649291),(-2719696793371279,0),(306079762770846,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L13590S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13590S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13590S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L13591S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13591S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13591S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L13591S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13591S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13591S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L13591S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13591S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13591S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L13598S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13598S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13598S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L13630S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13630S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13630S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L13640S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13640S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13640S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L13640S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13640S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13640S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L13640S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13640S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13640S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L13640S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13640S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13640S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L13843S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13843S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13843S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L13843S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13843S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13843S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L13843S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13843S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13843S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L13843S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13843S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13843S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L13844S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13844S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13844S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L13847S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L13847S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L13847S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0052
