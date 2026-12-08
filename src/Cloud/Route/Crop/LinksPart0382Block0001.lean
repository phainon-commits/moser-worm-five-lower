import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0001
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,129,2,0),[(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,129,3,0),[(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4437874454696621,6458161865649291),(0,2719696793371278),(0,2152720621883097)]),((382,132,0,0),[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)]),((382,132,1,0),[(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105102871257153),(0,2719696793371278),(0,4192459980346306)]),((382,132,3,0),[(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]),((382,132,7,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]),((382,148,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,14958332363542030),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6753738513513170),(2719696793371278,5439393586742556),(0,4216135944019348)]),((382,148,1,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,14958332363542030),(4036351166030806,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,6753698161260509),(0,2719696793371278),(0,3444770929058376)]),((382,148,3,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,7848767505918065),(0,5439393586742556),(0,4305441243766194)]),((382,148,5,0),[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8605326126456124),(0,5439393586742556),(0,4305441243766194)]),((382,148,7,0),[(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,8605318920696720),(0,5439393586742556),(0,4305441243766194)]),((382,148,9,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(5199299124560061,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,148,10,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5003487656793574,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,148,11,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5003489818521396,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,149,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,7550400788013038),(2719696793371278,5439393586742556),(0,4089324666575760)]),((382,149,1,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(14958332363542030,16318180760227669),(4036351166030806,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,7550358274032556),(0,2719696793371278),(0,3213048838727148)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L129S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L129S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L129S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L129S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L129S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L129S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L132S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L132S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L132S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L132S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L132S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L132S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L132S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L132S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L132S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L132S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L132S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L132S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L148S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L148S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L148S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L148S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L148S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L148S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L148S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L148S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L148S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L148S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L149S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L149S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0001
