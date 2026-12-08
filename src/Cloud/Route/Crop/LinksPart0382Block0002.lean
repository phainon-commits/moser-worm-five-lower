import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0002
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,149,2,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(4305441243766194,7295066865267462),(0,5439393586742556),(0,4305441243766194)]),((382,149,3,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8564557380901345),(0,5439393586742556),(0,4305441243766194)]),((382,149,6,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(5439393586742556,8159090380113834),(5374907084110193,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,149,7,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5182967991447305,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,149,8,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(5182973756054828,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,150,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,17678029156913308),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,7220193260454531),(0,5439393586742556),(0,4305441243766194)]),((382,150,1,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8344719749554793),(0,5439393586742556),(0,4305441243766194)]),((382,150,4,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4928745196801793,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,150,5,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(5439393586742556,10878787173485113),(4928745196801793,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,159,6,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4752679671529520,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,159,7,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4752683994985163,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,160,0,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,17678029156913308),(3767261088295419,4305441243766194),(13598483966856391,15690046786663708),(4305441243766194,6797280755862469),(0,5439393586742556),(0,3506505552174430)]),((382,160,1,0),[(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,17678029156913308),(3767261088295419,4305441243766194),(10878787173485113,13598483966856391),(4305441243766194,8019424388181851),(0,5439393586742556),(0,4305441243766194)]),((382,160,5,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4552252194288964,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,160,6,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(4552252194288964,8610882487532388),(0,5439393586742556),(0,4305441243766194)]),((382,229,0,0),[(7074237752028440,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(5381801554707742,6358978910911726),(5439393586742556,5779355685913965),(6189071787913903,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L149S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L149S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L149S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L149S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L149S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L149S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L149S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L150S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L150S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L150S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L150S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L150S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L150S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L150S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L150S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L150S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L150S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L150S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L150S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L159S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L159S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L159S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L159S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L159S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L159S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L160S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L160S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L160S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L160S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L160S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L160S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L160S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L160S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L160S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L160S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L160S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L160S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L229S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L229S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L229S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0002
